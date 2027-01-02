import Task5Graph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
namespace Task5

private def count (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => count f n + (f n).toNat

private theorem count_card (f : ℕ → Bool) (n : ℕ) :
    count f n = ((Finset.range n).filter (fun i => f i = true)).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,Finset.range_add_one]
    by_cases h : f n = true <;> simp [Finset.filter_insert,h]

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

private theorem of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    exact ih h.1 (by omega)

set_option maxHeartbeats 4000000 in
private theorem points : every (fun i => count (inBlock i) 246 == 32) 128 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem blocks : every (fun i => count (fun p => inBlock p (i+128)) 128 ==
    (if i+128 < 136 then 16 else if i+128 < 232 then 32 else 64)) 118 = true := by
  decide +kernel


theorem degree_point (i : Fin 246) (hi : i.val < 128) : G.degree i = 32 := by
  have h := beq_iff_eq.mp (of_every points _ hi)
  change count (inBlock i.val) 246 = 32 at h
  rw [← h,count_card,← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    rw [G.mem_neighborFinset] at hj
    obtain (⟨_,_,had⟩ | ⟨_,hbad,_⟩) := hj
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,had⟩
    · omega
  · exact fun _ _ _ _ => Fin.ext
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hle := Finset.mem_range.mp hj
    have hb : 128 ≤ j := by
      by_contra! ht
      simp [inBlock,direction,first,show j < 136 by omega] at hj'
      omega
    exact ⟨⟨j,hle⟩,(G.mem_neighborFinset _ _).mpr (Or.inl ⟨hi,hb,hj'⟩),rfl⟩

theorem degree_block (i : Fin 246) (hi : 128 ≤ i.val) :
    G.degree i = if i.val < 136 then 16 else if i.val < 232 then 32 else 64 := by
  have h := beq_iff_eq.mp (of_every blocks (i.val-128) (by omega))
  rw [Nat.sub_add_cancel hi,count_card] at h
  rw [← h,← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    rw [G.mem_neighborFinset] at hj
    obtain (⟨hbad,_,_⟩ | ⟨hj,_,had⟩) := hj
    · omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,had⟩
  · exact fun _ _ _ _ => Fin.ext
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have ht := Finset.mem_range.mp hj
    exact ⟨⟨j,by omega⟩,(G.mem_neighborFinset _ _).mpr (Or.inr ⟨ht,hi,hj'⟩),rfl⟩

private theorem common : every (fun p =>
    inBlock p 232 || inBlock p 234 || inBlock p 236) 128 = true := by decide +kernel

private theorem point_reach (i : Fin 246) (hi : i.val < 128) : G.Reachable i 0 := by
  have h := of_every common i.val hi
  simp only [Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact (show G.Adj i 232 from Or.inl ⟨hi,by decide,h⟩).reachable.trans
      (show G.Adj 232 0 from by decide +kernel).reachable
  · exact (show G.Adj i 234 from Or.inl ⟨hi,by decide,h⟩).reachable.trans
      (show G.Adj 234 0 from by decide +kernel).reachable
  · exact (show G.Adj i 236 from Or.inl ⟨hi,by decide,h⟩).reachable.trans
      (show G.Adj 236 0 from by decide +kernel).reachable

theorem has_neighbor (i : Fin 246) : ∃ j, G.Adj i j := by
  have hp : 0 < G.degree i := by
    by_cases hi : i.val < 128
    · rw [degree_point i hi]; decide
    · rw [degree_block i (by omega)]; split_ifs <;> decide
  rw [← G.card_neighborFinset_eq_degree,Finset.card_pos] at hp
  simpa [Finset.Nonempty] using hp

private theorem reach (i : Fin 246) : G.Reachable i 0 := by
  by_cases hi : i.val < 128
  · exact point_reach i hi
  obtain ⟨j,hj⟩ := has_neighbor i
  exact hj.reachable.trans (point_reach j ((Or.resolve_left hj (fun h => hi h.1)).1))

theorem connected : G.Connected :=
  ⟨fun i j => (reach i).trans (reach j).symm⟩

private def separate (f g : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => (f n != g n) || separate f g n

private theorem separated {f g : ℕ → Bool} {n : ℕ} (h : separate f g n = true) :
    ∃ k, k < n ∧ f k ≠ g k := by
  induction n with
  | zero => simp [separate] at h
  | succ n ih =>
    rw [separate,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨n,by omega,by simpa using h⟩
    · obtain ⟨k,hk,hne⟩ := ih h
      exact ⟨k,by omega,hne⟩

private def distinguish (f : ℕ → ℕ → Bool) (n m : ℕ) :=
  every (fun i => every (fun j => (i == j) || separate (f i) (f j) m) n) n

set_option maxHeartbeats 4000000 in
private theorem distinctPoints : distinguish (fun i k => inBlock i (128+k)) 128 118 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem distinctBlocks : distinguish (fun i p => inBlock p (128+i)) 118 128 = true := by
  decide +kernel

private theorem distinct {f : ℕ → ℕ → Bool} {n m : ℕ}
    (h : distinguish f n m = true) {i j : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j) :
    ∃ k, k<m ∧ f i k ≠ f j k := by
  unfold distinguish at h
  have ht := of_every (of_every h i hi) j hj
  simp only [Bool.or_eq_true,beq_iff_eq] at ht
  exact separated (ht.resolve_left hne)

private theorem separates {i j k : Fin 246} (h : G.neighborSet i = G.neighborSet j) :
    G.Adj i k ↔ G.Adj j k := by
  change k ∈ G.neighborSet i ↔ k ∈ G.neighborSet j
  rw [h]

theorem twin_free : Function.Injective G.neighborSet := by
  intro i j h
  by_contra hne
  have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  by_cases hi : i.val < 128 <;> by_cases hj : j.val < 128
  · obtain ⟨k,hk,hdiff⟩ := distinct distinctPoints hi hj hval
    let v : Fin 246 := ⟨128+k,by omega⟩
    have hv := separates (k:=v) h
    change (_ ∨ _) ↔ (_ ∨ _) at hv
    simp only [v,hi,hj,show 128 ≤ 128+k by omega,show ¬128+k<128 by omega,
      true_and,false_and,or_false] at hv
    exact hdiff (Bool.eq_iff_iff.mpr hv)
  · obtain ⟨v,hv⟩ := has_neighbor i
    have hw := (separates h).mp hv
    change (_ ∨ _) at hw hv
    rcases hv with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rcases hw with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · obtain ⟨v,hv⟩ := has_neighbor j
    have hw := (separates h).mpr hv
    change (_ ∨ _) at hw hv
    rcases hv with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rcases hw with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · obtain ⟨k,hk,hdiff⟩ := distinct distinctBlocks (i:=i.val-128) (j:=j.val-128)
      (by omega) (by omega) (by omega)
    let v : Fin 246 := ⟨k,by omega⟩
    have hv := separates (k:=v) h
    change (_ ∨ _) ↔ (_ ∨ _) at hv
    simp only [v,hi,hj,hk,show 128 ≤ i.val by omega,show 128 ≤ j.val by omega,
      true_and,false_and,false_or] at hv
    simp only [Nat.add_sub_of_le (show 128 ≤ i.val by omega),
      Nat.add_sub_of_le (show 128 ≤ j.val by omega)] at hdiff
    exact hdiff (Bool.eq_iff_iff.mpr hv)

#print axioms degree_block
#print axioms connected
#print axioms twin_free
end Task5

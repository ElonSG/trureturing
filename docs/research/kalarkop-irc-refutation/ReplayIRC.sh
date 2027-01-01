#!/bin/sh
set -eu
awk '
function side(i) { if (i<4) return 0; if(i<7) return 1; if(i<10) return 2; return 3 }
function added(i,j) {
  if(i>j) return added(j,i)
  return (i==4 && (j==7 || j==10)) || (i==0 && j==7) || (i==1 && j==10)
}
function adj(i,j,p,q) {
  p=side(i); q=side(j)
  return (p!=q && int(p/2)==int(q/2)) || added(i,j)
}
function closed_nbr(v,w) {return v==w || adj(v,w)}
function has_private(u,v,t,w) {
  for(w=0;w<13;w++) if(closed_nbr(u,w) && !closed_nbr(v,w) && !closed_nbr(t,w)) return 1
  return 0
}
function committee(a,b,c,d, i,j,w,good) {
  chosen[0]=a; chosen[1]=b; chosen[2]=c; chosen[3]=d
  for(i=0;i<4;i++) {
    good=0
    for(w=0;w<13;w++) {
      if(!closed_nbr(chosen[i],w)) continue
      for(j=0;j<4;j++) if(j!=i && closed_nbr(chosen[j],w)) break
      if(j==4) {good=1; break}
    }
    if(!good) return 0
  }
  return 1
}
BEGIN {
  split("2 1 1 1 0 0 0 1 1 1 2 2 2",colors," ")
  for(i=0;i<13;i++) {
    if(adj(i,i)) exit 1
    for(j=i+1;j<13;j++) if(adj(i,j)) {
      edges++
      touches[side(i),side(j)]=1
      if(colors[i+1]==colors[j+1]) exit 2
    }
  }
  if(edges!=25 || !adj(4,7) || !adj(7,10) || !adj(4,10)) exit 3
  for(i=0;i<4;i++) for(j=i+1;j<4;j++) if(!touches[i,j]) exit 4
  split("0 4 4 4 0 0 0 0 10 10 4 7 7",parent," ")
  for(i=0;i<13;i++) {
    p=i
    for(steps=0;p!=0 && steps<13;steps++) {
      q=parent[p+1]
      if(!adj(p,q)) exit 5
      p=q
    }
    if(p!=0) exit 6
  }
  for(a=0;a<4;a++) for(b=4;b<7;b++) for(c=7;c<10;c++) for(d=10;d<13;d++) {
    committees++
    if(!committee(a,b,c,d)) exit 7
  }
  if(committees!=108) exit 8
  split("2 5 8 11",anchor," ")
  for(v=0;v<13;v++) {
    p=side(v)
    u=anchor[p+1]
    t=anchor[(p%2==0?p+1:p-1)+1]
    if(v==u) continue
    if(!adj(u,t)||!adj(v,t)||has_private(u,v,t)) exit 9
    obstacles++
  }
  if(obstacles!=9) exit 10
  printf "vertices=13, edges=%d, connected, triangle=(4,7,10), proper 3-coloring\n",edges
  printf "all %d part-color rainbow committees are irredundant\n",committees
  printf "%d same-part obstructions, six cross-part color inequalities\n",obstacles
}
'

ClearAll[x,y]; pts=Select[Tuples[{-1,0,1},5],#.#==2&];
a=Tuples[Range[0,4],2]; b=Tuples[Range[0,6],2];
norm[p_]:=p[[1]]^2+p[[1]]p[[2]]+p[[2]]^2;
short=Select[Tuples[Range[-3,3],2],0<norm[#]<=6&];
cols=Select[b,Function[z,AllTrue[short,Mod[#.z,6]!=0&]]];
pasc=Flatten[Table[Table[Binomial[n,k],{k,Union[Range[1,Min[8,n-1]],Range[Max[1,n-8],n-1]]}],{n,2,3004}]];
bar=Reap[Module[{m=0},Do[m=Max[m,n-1+PrimeNu[n-1]];If[m<=n,Sow[n]],{n,2,50000}]]][[2,1]];
{Length[pts],Min[SquaredEuclideanDistance@@#&/@Subsets[pts,{2}]],Length[short],cols,Count[pasc,3003],Length[bar],Select[bar,OddQ]}

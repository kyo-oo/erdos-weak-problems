Clear[profile]; profile[h_] := Module[{v=Range[1,2^h],a,lo,up},
 a=v;lo=2 v;up=2 v+1;
 Do[a=Floor[(3 a+1)/2];lo=2^(n+1) a;up=MapThread[Min,{3 up,lo+2^n}],{n,1,h}];
 {h,Count[Sign[up-lo],1],Count[Sign[up-lo],0],Max[up-lo],Min[up-lo]}];
 Table[profile[h],{h,4,17}]

ClearAll[f,delay];f[n_,x_]:=Module[{d=4x-n,w=n x},d>0&&AnyTrue[Divisors[w^2],Mod[#+w,d]==0&&Mod[Quotient[w^2,#]+w,d]==0&]];
delay[n_]:=SelectFirst[Range[0,32],f[n,Quotient[n,4]+1+#]&,99];
p=Select[Range[1,800000,24],PrimeQ];
q=delay/@p;
{Length[p],Max[q],FirstCase[Transpose[{p,q}],{n_,v_}/;v==Max[q]:>{n,v}],Counts[q]}

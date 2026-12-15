# Check every pair of Durfee rank at most two against GAP's character tables.
# Hook conjugation permits us to stop at the middle leg.
Qhook := j -> (j^4+2*j^3-4*j^2+19*j+3+3*(-1)^(j*(j+1)/2))/6;;
HookGap := function(p)
    local cols;
    if Length(p)<2 or p[2]<2 then return -1; fi;
    cols := Number(p, x->x>=2);
    return Minimum(p[1]-p[2],p[2]-2,cols-2,Length(p)-cols);
end;;
CheckHooks := function(n)
    local T,P,ind,vals,j,hook,weight,A,B,q,maxg,k,i,g,m,expected,count;
    T:=CharacterTable("Symmetric",n);
    P:=List(CharacterParameters(T), c->c[2]);
    ind:=Filtered([1..Length(P)], i->Length(P[i])<3 or P[i][3]<=2);
    vals:=List(Irr(T),ValuesOfClassFunction);
    A:=vals{ind};
    count:=0;
    for j in [0..QuoInt(n-1,2)] do
        hook:=Concatenation([n-j],List([1..j], x->1));
        weight:=ListN(SizesConjugacyClasses(T),vals[Position(P,hook)],\*);
        q:=Qhook(j);
        m:=QuoInt(j+1,2);
        maxg:=0;
        for i in [1..Length(ind)] do
            B:=ListN(weight,A[i],\*);
            for k in [1..i] do
                g:=B*A[k]/Factorial(n);
                expected:=i=k and (j=0 or HookGap(P[ind[i]])>=m);
                if g>q or (g=q)<>expected then
                    Error("Mismatch: ", n, " ", j, " ", P[ind[i]], " ",P[ind[k]]," ", g);
                fi;
                count:=count+1;
                maxg:=Maximum(maxg,g);
            od;
        od;
        if (maxg=q)<>(j=0 or n>=6*m+4) then Error("Threshold mismatch"); fi;
    od;
    Print("n = ",n,"   ",count," checks passed\n");
end;;
for n in [1..18] do CheckHooks(n); od;
QUIT;

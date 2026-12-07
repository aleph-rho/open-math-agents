import OMAReductions.R_mo_511219_R1
import Mathlib
namespace OMA.P_mo_511219_R1_H3
open Finset
abbrev Q:=ℚ
abbrev G (n:ℕ):Q:=n
def F (v k:ℕ):ℤ:=if v<=2 then (if k=0 then 1 else 0)
 else if k<=v-3 then (((v-2 - k)*(v-3+k).choose k/(v-2):ℕ):ℤ)
 else 0
def shift (a:ℕ->ℤ)(i k:ℕ):ℤ:=if i<=k then a (k-i) else 0
def P (v j k:ℕ):ℤ:=∑ i∈range (k+1),F j i*F (v-j) (k-i)
def N (v j k:ℕ):ℤ:=shift (F v) 1 k+F (v-1) k+shift (F (v-1)) 1 k -
 2*shift (F (v-1)) 2 k-shift (P v j) 1 k+shift (P v j) 2 k
def C (m:ℕ):ℤ:=F (m+3) m
def M (n k:ℕ):ℤ:=shift (F n) 1 k+F (n-1) k+shift (F (n-1)) 1 k-2*shift (F (n-1)) 2 k
def Δ (n j k:ℕ):ℤ:=shift (P n j) 1 k-shift (P n j) 2 k
lemma D1Δ (n j k:ℕ):N n j k=M n k - Δ n j k:=by
 unfold N M Δ;ring
lemma Gd (v k:ℕ):0<=F v k:=by
 unfold F;split_ifs<;> positivity
lemma I3 (v:ℕ):F v 0=1:=by
 unfold F
 by_cases hv:v<=2
 . simp[hv]
 . have b:0<=v-3:=Nat.zero_le _;simp only[hv,↓reduceIte,b,Nat.sub_zero,Nat.add_zero,Nat.choose_zero_right,mul_one];have a:0< v-2:=(by omega);rw[Nat.div_self a];rfl
lemma I4 {v:ℕ}(a:v<=2)(k:ℕ):F v k=if k=0 then 1 else 0:=by
 simp[F,a]
lemma G4 {v k:ℕ}(a:3<=v)(b:v-3< k):F v k=0:=by
 have c:¬ v<=2:=(by omega);have d:¬ k<=v-3:=(by omega);simp[F,c,d]
lemma Il (n k:ℕ) : (n+1)*n.choose k=(n+1).choose (k+1)*(k+1):=by
 have h:=Nat.add_one_mul_choose_eq n k;linarith
lemma O6 (m k:ℕ)(b:1<=k)(a:k<=m) : m*((m-1+k).choose k-(m-1+k).choose (k-1))= (m-k)*(m-1+k).choose k:=by
 cases k with
 | zero=> omega
 | succ j=>
  have c:=Nat.choose_succ_right_eq (m-1+(j+1)) j;have d:m-1+(j+1)-j=m:=(by omega);rw[d]at c;simp only[Nat.add_sub_cancel];have e:(m-1+(j+1)).choose j<=(m-1+(j+1)).choose (j+1):=by
   nlinarith
  zify [e,a]at c ⊢
  linarith
lemma J0 {v k:ℕ}(c:3<=v)(a:1<=k)(b:k<=v-3) : F v k=(((v-3+k).choose k:ℕ):ℤ)-(((v-3+k).choose (k-1):ℕ):ℤ):=by
 have d:0< v-2:=(by omega);have m:¬ v<=2:=(by omega);simp only[F,m,↓reduceIte,b];have g:=O6 (v-2) k a (by omega);have e:v-2 - 1=v-3:=(by omega);rw[e]at g;have h:(v-2 - k)*(v-3+k).choose k/(v-2)=(v-3+k).choose k-(v-3+k).choose (k-1):=by
  rw[<- g,Nat.mul_div_cancel_left _ d]
 rw[h];have l:(v-3+k).choose (k-1)<=(v-3+k).choose k:=by
  rcases k with _ | j
  . omega
  . simp only[Nat.add_sub_cancel];have f:=Nat.choose_succ_right_eq (v-3+(j+1)) j;have i:v-3+(j+1)-j=v-2:=(by omega);rw[i]at f;have hle':j+1<=v-2:=(by omega);nlinarith
 exact Nat.cast_sub l
lemma J7 {v k:ℕ}(a:3<=v)(b:k<=v-3) : ((v-2:ℕ):ℤ)*F v k= ((v-2 - k:ℕ):ℤ)*(((v-3+k).choose k:ℕ):ℤ):=by
 rcases Nat.eq_zero_or_pos k with rfl | hk1
 . rw[I3];simp
 . rw[J0 a hk1 b];have e:=O6 (v-2) k hk1 (by omega);have c:v-2 - 1=v-3:=(by omega);rw[c]at e;have g:(v-3+k).choose (k-1)<=(v-3+k).choose k:=by
    rcases k with _ | j
    . omega
    . simp only[Nat.add_sub_cancel];have d:=Nat.choose_succ_right_eq (v-3+(j+1)) j;have f:v-3+(j+1)-j=v-2:=(by omega);rw[f]at d;have hle':j+1<=v-2:=(by omega);nlinarith
   have hid':((v-2:ℕ):ℤ)*((((v-3+k).choose k-(v-3+k).choose (k-1):ℕ):ℤ))=((v-2 - k:ℕ):ℤ)*(((v-3+k).choose k:ℕ):ℤ):=(by exact_mod_cast e);rw[Nat.cast_sub g]at hid';exact hid'
lemma Ky {v k:ℕ}(a:3<=v)(b:k<=v-3):0< F v k:=by
 have c:=J7 a b;have d:(0:ℤ)<((v-2:ℕ):ℤ):=(by omega);have e:(0:ℤ)<((v-2 - k:ℕ):ℤ):=(by omega);have f:(0:ℤ)<(((v-3+k).choose k:ℕ):ℤ):=Nat.cast_pos.mpr (Nat.choose_pos (by omega));nlinarith
lemma Ac (v k:ℕ):0< F v k↔k<=v-3:=by
 by_cases hv:v<=2
 . rw[I4 hv];have a:v-3=0:=(by omega);rw[a];split_ifs with hk<;> omega
 . constructor
   . intro h;by_contra hgt
     have:=G4 (by omega) (by omega:v-3< k)
     omega
   . intro hk;exact Ky (by omega) hk
lemma Jd {v:ℕ}(a:3<=v):F v (v-3)=C (v-3):=by
 unfold C
 have:v-3+3=v:=by omega
 rw[this]
lemma Be (m:ℕ):0< C m:=by
 unfold C;exact Ky (by omega) (by omega)
lemma Ie (m:ℕ):0<=C m:=(Be m).le
lemma Hs (m:ℕ):((m+1:ℕ):ℤ)*C m=(((2*m).choose m:ℕ):ℤ):=by
 have h:=J7 (v:=m+3) (k:=m) (by omega) (by omega);have a:m+3-2 - m=1:=(by omega);have b:m+3-2=m+1:=(by omega);have c:m+3-3+m=2*m:=(by omega);rw[a,b,c]at h;simpa [C] using h
lemma I1 (m a:ℕ)(b:a< m) : ((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*F (m+3) (a+1)= ((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*F (m+3) a:=by
 have s:=J7 (v:=m+3) (k:=a+1) (by omega) (by omega);have t:=J7 (v:=m+3) (k:=a) (by omega) (by omega);have f:=Nat.choose_succ_right_eq (m+a+1) a;have g:(m+a+1).choose a*(m+1)=(m+a).choose a*(m+a+1):=by
  have j:(m+a+1).choose a=(m+a+1).choose (m+1):=by
   rw[<- Nat.choose_symm (by omega:a<=m+a+1)];congr 1;omega
  have l:(m+a).choose a=(m+a).choose m:=by
   rw[<- Nat.choose_symm (by omega:a<=m+a)];congr 1;omega
  rw[j,l];have u:=Il (m+a) m;linarith
 have h:m+a+1-a=m+1:=(by omega);rw[h]at f;have e:(m+a+1).choose (a+1)*(a+1)=(m+a).choose a*(m+a+1):=by
  rw[f,g]
 have c:(((m+a+1).choose (a+1):ℕ):ℤ)*((a+1:ℕ):ℤ)=(((m+a).choose a:ℕ):ℤ)*((m+a+1:ℕ):ℤ):=(by exact_mod_cast e);have n:m+3-2 - (a+1)=m-a:=(by omega);have i:m+3-2=m+1:=(by omega);have p:m+3-3+(a+1)=m+a+1:=(by omega);have q:m+3-2 - a=m+1-a:=(by omega);have r:m+3-3+a=m+a:=(by omega);rw[n,i,p]at s;rw[q,i,r]at t;have d:(0:ℤ)<((m+1:ℕ):ℤ):=(by positivity);apply mul_left_cancel₀ d.ne'
 calc ((m+1:ℕ):ℤ)*(((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*F (m+3) (a+1))
       =((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*(((m+1:ℕ):ℤ)*F (m+3) (a+1)):=by ring
  _=((m+1-a:ℕ):ℤ)*((m-a:ℕ):ℤ)*((((m+a+1).choose (a+1):ℕ):ℤ)*((a+1:ℕ):ℤ)):=by rw[s];ring
  _=((m+1-a:ℕ):ℤ)*((m-a:ℕ):ℤ)*((((m+a).choose a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)):=by rw[c]
  _=((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*(((m+1-a:ℕ):ℤ)*(((m+a).choose a:ℕ):ℤ)):=by ring
  _=((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*(((m+1:ℕ):ℤ)*F (m+3) a):=by rw[<- t]
  _=((m+1:ℕ):ℤ)*(((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*F (m+3) a):=by ring
lemma O1 {v:ℕ}(a:4<=v):F v (v-4)=C (v-3):=by
 have h:=I1 (v-3) (v-4) (by omega);have c:v-3+3=v:=(by omega);have d:v-4+1=v-3:=(by omega);have e:v-3+1-(v-4)=2:=(by omega);have f:v-3 - (v-4)=1:=(by omega);have g:v-3+(v-4)+1=2*(v-3):=(by omega);rw[c,d,e,f,g]at h;rw[Jd (by omega)]at h;push_cast at h;have b:(0:ℤ)<2*((v-3:ℕ):ℤ):=(by omega);nlinarith
lemma V8 (m:ℕ):((m+2:ℕ):ℤ)*C (m+1)=2*((2*m+1:ℕ):ℤ)*C m:=by
 have d:=Hs (m+1);have j:=Hs m;have e:2*(m+1)=2*m+2:=(by omega);rw[e]at d;have f:(2*m+2).choose (m+1)*(m+1)=(2*m+2)*(2*m+1).choose m:=by
  have:=Il (2*m+1) m
  linarith
 have g:(2*m+1).choose m*(m+1)=(2*m+1)*(2*m).choose m:=by
  have b:(2*m+1).choose m=(2*m+1).choose (m+1):=by
   rw[<- Nat.choose_symm (by omega:m<=2*m+1)];congr 1;omega
  rw[b]
  have:=Il (2*m) m
  linarith
 have k:(2*m+2).choose (m+1)*(m+1)=2*(2*m+1)*(2*m).choose m:=by
  have c:0< m+1:=(by omega);apply Nat.eq_of_mul_eq_mul_right c
  calc (2*m+2).choose (m+1)*(m+1)*(m+1)
        =(2*m+2)*((2*m+1).choose m*(m+1)):=by rw[f];ring
   _=(2*m+2)*((2*m+1)*(2*m).choose m):=by rw[g]
   _=2*(2*m+1)*(2*m).choose m*(m+1):=by ring
 have h:(((2*m+2).choose (m+1):ℕ):ℤ)*((m+1:ℕ):ℤ)=2*((2*m+1:ℕ):ℤ)*(((2*m).choose m:ℕ):ℤ):=(by exact_mod_cast k);have a:(0:ℤ)<((m+1:ℕ):ℤ):=(by positivity);apply mul_left_cancel₀ a.ne';have i:m+1+1=m+2:=(by omega);rw[i]at d
 calc ((m+1:ℕ):ℤ)*(((m+2:ℕ):ℤ)*C (m+1))
       =(((2*m+2).choose (m+1):ℕ):ℤ)*((m+1:ℕ):ℤ):=by rw[<- d];ring
  _=2*((2*m+1:ℕ):ℤ)*(((2*m).choose m:ℕ):ℤ):=h
  _=2*((2*m+1:ℕ):ℤ)*(((m+1:ℕ):ℤ)*C m):=by rw[<- j]
  _=((m+1:ℕ):ℤ)*(2*((2*m+1:ℕ):ℤ)*C m):=by ring
lemma Y7 (a b:ℕ):C a*C b<=C (a+b):=by
 induction a with
 | zero=>
  have g:C 0=1:=(by simp[C,I3]);simp[g]
 | succ a ih=>
  have k:=V8 a;have l:=V8 (a+b);have h:a+1+b=a+b+1:=(by omega);rw[h];have c:(0:ℤ)<((a+2:ℕ):ℤ):=(by positivity);have d:(0:ℤ)<((a+b+2:ℕ):ℤ):=(by positivity);have e:2*((2*a+1:ℕ):ℤ)*((a+b+2:ℕ):ℤ)<=2*((2*(a+b)+1:ℕ):ℤ)*((a+2:ℕ):ℤ):=by
   push_cast;nlinarith
  have i:0<=C b:=Ie b;have j:0<=C a:=Ie a;have f:((a+2:ℕ):ℤ)*((a+b+2:ℕ):ℤ)*(C (a+1)*C b)<=((a+2:ℕ):ℤ)*((a+b+2:ℕ):ℤ)*C (a+b+1):=by
   calc ((a+2:ℕ):ℤ)*((a+b+2:ℕ):ℤ)*(C (a+1)*C b)
         =((a+b+2:ℕ):ℤ)*(((a+2:ℕ):ℤ)*C (a+1))*C b:=by ring
    _=(2*((2*a+1:ℕ):ℤ)*((a+b+2:ℕ):ℤ))*(C a*C b):=by rw[k];ring
    _<=(2*((2*(a+b)+1:ℕ):ℤ)*((a+2:ℕ):ℤ))*(C a*C b):=mul_le_mul_of_nonneg_right e (mul_nonneg j i)
    _<=(2*((2*(a+b)+1:ℕ):ℤ)*((a+2:ℕ):ℤ))*C (a+b):=mul_le_mul_of_nonneg_left ih (by positivity)
    _=((a+2:ℕ):ℤ)*(2*((2*(a+b)+1:ℕ):ℤ)*C (a+b)):=by ring
    _=((a+2:ℕ):ℤ)*(((a+b+2:ℕ):ℤ)*C (a+b+1)):=by rw[<- l]
    _=((a+2:ℕ):ℤ)*((a+b+2:ℕ):ℤ)*C (a+b+1):=by ring
  exact le_of_mul_le_mul_left f (mul_pos c d)
lemma I5 (m d:ℕ)(a:d< m) : ((d+1:ℕ):ℤ)*((2*m-d:ℕ):ℤ)*F (m+3) (m-d - 1)= ((d+2:ℕ):ℤ)*((m-d:ℕ):ℤ)*F (m+3) (m-d):=by
 have h:=I1 m (m-d - 1) (by omega);have b:m-d - 1+1=m-d:=(by omega);have c:m+1-(m-d - 1)=d+2:=(by omega);have e:m-(m-d - 1)=d+1:=(by omega);have f:m+(m-d - 1)+1=2*m-d:=(by omega);rw[b,c,e,f]at h;linarith
lemma Xp {a b d:ℕ}(c:a<=b)(e:d<=a) : C b*F (a+3) (a-d)<=C a*F (b+3) (b-d):=by
 induction d with
 | zero=> simp[C,mul_comm]
 | succ d k=>
  have ih':=k (by omega);have i:=I5 a d (by omega);have j:=I5 b d (by omega);have l:a-d - 1=a-(d+1):=(by omega);have m:b-d - 1=b-(d+1):=(by omega);rw[l]at i;rw[m]at j;have g:(0:ℤ)<((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ):=by
   have:0<2*a-d:=by omega
   have:0<2*b-d:=by omega
   positivity
  have f:((a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ)<=((b-d:ℕ):ℤ)*((2*a-d:ℕ):ℤ):=by
   zify [show d<=a by omega,show d<=b by omega,show d<=2*a by omega,show d<=2*b by omega]
   nlinarith
  have h:((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ)*(C b*F (a+3) (a-(d+1)))<=((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ)*(C a*F (b+3) (b-(d+1))):=by
   calc ((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ)*(C b*F (a+3) (a-(d+1)))
         =((2*b-d:ℕ):ℤ)*C b*(((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*F (a+3) (a-(d+1))):=by ring
    _=((d+2:ℕ):ℤ)*(((a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ))*(C b*F (a+3) (a-d)):=by rw[i];ring
    _<=((d+2:ℕ):ℤ)*(((b-d:ℕ):ℤ)*((2*a-d:ℕ):ℤ))*(C b*F (a+3) (a-d)):=mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left f (by positivity))
     (mul_nonneg (Ie b) (Gd _ _))
    _<=((d+2:ℕ):ℤ)*(((b-d:ℕ):ℤ)*((2*a-d:ℕ):ℤ))*(C a*F (b+3) (b-d)):=mul_le_mul_of_nonneg_left ih' (by positivity)
    _=((2*a-d:ℕ):ℤ)*C a*(((d+2:ℕ):ℤ)*((b-d:ℕ):ℤ)*F (b+3) (b-d)):=by ring
    _=((2*a-d:ℕ):ℤ)*C a*(((d+1:ℕ):ℤ)*((2*b-d:ℕ):ℤ)*F (b+3) (b-(d+1))):=by rw[<- j]
    _=((d+1:ℕ):ℤ)*((2*a-d:ℕ):ℤ)*((2*b-d:ℕ):ℤ)*(C a*F (b+3) (b-(d+1))):=by ring
  exact le_of_mul_le_mul_left h g
lemma O3 {v:ℕ}(a:3<=v)(k:ℕ) : F v k-shift (F v) 1 k=F (v-1) k-if k=v-2 then C (v-3) else 0:=by
 rcases k with _ | k
 . simp only[shift,show ¬ (1:ℕ)<=0 by omega,↓reduceIte,I3,sub_zero];have b:¬ (0:ℕ)=v-2:=(by omega);simp[b]
 . simp only[shift,Nat.succ_le_succ_iff,Nat.zero_le,↓reduceIte,Nat.add_sub_cancel]
   by_cases hv3:v=3
   . subst hv3
     rcases k with _ | k
     . simp[G4,I3,I4,C]
     . simp[G4,I4]
   . have d:4<=v:=by omega
     by_cases hk1:k+1<=v-4
     . have b:k+1 ≠ v-2:=(by omega);simp only[b,↓reduceIte,sub_zero];rw[J0 a (by omega) (by omega),J0 (by omega:3<=v-1) (by omega) (by omega)]
       rcases k with _ | j
       . rw[I3];have e:v-3+1=v-2:=(by omega);have f:v-1 - 3+1=v-3:=(by omega);rw[e,f];simp[Nat.choose_one_right];omega
       . rw[J0 a (by omega) (by omega)];have g:(v-3+(j+2)).choose (j+2)=(v-3+(j+1)).choose (j+1)+(v-3+(j+1)).choose (j+2):=by
          have:=Nat.choose_succ_succ (v-3+(j+1)) (j+1)
          simpa only[Nat.succ_eq_add_one,show v-3+(j+1)+1=v-3+(j+2) by omega] using this
         have h:(v-3+(j+2)).choose (j+1)=(v-3+(j+1)).choose j+(v-3+(j+1)).choose (j+1):=by
          have:=Nat.choose_succ_succ (v-3+(j+1)) j
          simpa only[Nat.succ_eq_add_one,show v-3+(j+1)+1=v-3+(j+2) by omega] using this
         have i:v-1 - 3+(j+2)=v-3+(j+1):=(by omega);have l:j+2-1=j+1:=(by omega);have m:j+1-1=j:=(by omega);rw[i,l,m];push_cast [g,h];ring
     . by_cases hk2:k+1=v-3
       . have b:k+1 ≠ v-2:=(by omega);have c:k=v-4:=(by omega);rw[if_neg b,hk2,c,Jd a,O1 d,G4 (by omega) (by omega)];ring
       . by_cases hk3:k+1=v-2
         . have c:k=v-3:=(by omega);rw[if_pos hk3,hk3,c,G4 a (by omega),Jd a,G4 (by omega) (by omega)]
         . have b:k+1 ≠ v-2:=(by omega);rw[if_neg b,G4 a (by omega),G4 a (by omega),G4 (by omega) (by omega)]
theorem F_log_concave {n k:ℕ}(hn:3<=n)(hk:1<=k) : F n (k-1)*F n (k+1)<=F n k^2:=by
 by_cases hk2:n-3< k+1
 . rw[G4 hn hk2,mul_zero];positivity
 . have r:k+1<=n-3:=(by omega);set m:=n-3;have c:n=m+3:=(by omega);rw[c];have i:=I1 m k (by omega);have g:=I1 m (k-1) (by omega);have j:k-1+1=k:=(by omega);rw[j]at g;have d:(0:ℤ)<((m+1-k:ℕ):ℤ)*((k+1:ℕ):ℤ):=by
    have:0< m+1-k:=by omega
    positivity
   have e:(0:ℤ)<((m-(k-1):ℕ):ℤ)*((m+(k-1)+1:ℕ):ℤ):=by
    have:0< m-(k-1):=by omega
    positivity
   have f:(((m+1-k:ℕ):ℤ)*((k+1:ℕ):ℤ))*(((m-(k-1):ℕ):ℤ)*((m+(k-1)+1:ℕ):ℤ))*(F (m+3) (k-1)*F (m+3) (k+1))=(((m-k:ℕ):ℤ)*((m+k+1:ℕ):ℤ))*(((m+1-(k-1):ℕ):ℤ)*((k:ℕ):ℤ))*(F (m+3) k^2):=by
    have y:(((m+1-k:ℕ):ℤ)*((k+1:ℕ):ℤ)*F (m+3) (k+1))*(((m-(k-1):ℕ):ℤ)*((m+(k-1)+1:ℕ):ℤ)*F (m+3) (k-1))=(((m-k:ℕ):ℤ)*((m+k+1:ℕ):ℤ)*F (m+3) k)*(((m+1-(k-1):ℕ):ℤ)*((k:ℕ):ℤ)*F (m+3) k):=by
     rw[i,<- g]
    linarith
   have b:(((m-k:ℕ):ℤ)*((m+k+1:ℕ):ℤ))*(((m+1-(k-1):ℕ):ℤ)*((k:ℕ):ℤ))<=(((m+1-k:ℕ):ℤ)*((k+1:ℕ):ℤ))*(((m-(k-1):ℕ):ℤ)*((m+(k-1)+1:ℕ):ℤ)):=by
    have s:((m-(k-1):ℕ):ℤ)=(m:ℤ)-(k:ℤ)+1:=(by omega);have t:((m+1-k:ℕ):ℤ)=(m:ℤ)-(k:ℤ)+1:=(by omega);have u:((m-k:ℕ):ℤ)=(m:ℤ)-(k:ℤ):=(by omega);have v:((m+1-(k-1):ℕ):ℤ)=(m:ℤ)-(k:ℤ)+2:=(by omega);have w:((m+(k-1)+1:ℕ):ℤ)=(m:ℤ)+(k:ℤ):=(by omega);have x:((m+k+1:ℕ):ℤ)=(m:ℤ)+(k:ℤ)+1:=(by omega);rw[s,t,u,v,w,x];push_cast;have h:(0:ℤ)<=(m:ℤ)-(k:ℤ):=(by omega);have l:(0:ℤ)<=(k:ℤ):=(by omega);have p:(0:ℤ)<=(m:ℤ):=(by omega);nlinarith [sq_nonneg ((m:ℤ)-(k:ℤ)),mul_nonneg h l,mul_nonneg h p]
   have q:0<=F (m+3) k^2:=sq_nonneg _;have a:=mul_le_mul_of_nonneg_right b q;rw[<- f]at a;exact le_of_mul_le_mul_left a (mul_pos d e)
lemma Ou (v:ℕ){k:ℕ}(a:1<=k) : F v (k-1)*F v (k+1)<=F v k^2:=by
 by_cases hv:3<=v
 . exact F_log_concave hv a
 . rw[I4 (by omega) (k+1)];simp;positivity
def Fz (v:ℕ)(i:ℤ):ℤ:=if 0<=i then F v i.toNat else 0
lemma Kz (v:ℕ)(i:ℤ):0<=Fz v i:=by
 unfold Fz;split_ifs<;> [exact Gd _ _;rfl]
lemma Ov (v n:ℕ):Fz v (n:ℤ)=F v n:=by
 simp[Fz]
lemma In (v:ℕ){i:ℤ}(hi:i<0):Fz v i=0:=by
 unfold Fz;simp[not_le.mpr hi]
lemma V9 (v:ℕ){i j:ℤ}(a:i+2<=j) : Fz v i*Fz v j<=Fz v (i+1)*Fz v (j-1):=by
 by_cases hi:i<0
 . rw[In v hi,zero_mul];exact mul_nonneg (Kz _ _) (Kz _ _)
 . push Not at hi;lift i to ℕ using hi;lift j to ℕ using (by omega:(0:ℤ)<=j);have hij':i+2<=j:=(by omega);have l:(i:ℤ)+1=((i+1:ℕ):ℤ):=(by omega);have m:(j:ℤ)-1=((j-1:ℕ):ℤ):=(by omega);rw[l,m,Ov,Ov,Ov,Ov]
   by_cases hj:v-3< j
   . by_cases hv:3<=v
     . rw[G4 hv hj,mul_zero];exact mul_nonneg (Gd _ _) (Gd _ _)
     . rw[I4 (by omega) j,if_neg (by omega),mul_zero];exact mul_nonneg (Gd _ _) (Gd _ _)
   . push Not at hj;obtain ⟨d,rfl⟩:∃ d,j=i+2+d:=⟨j-(i+2),by omega⟩;clear a hij' l m
     induction d with
     | zero=>
      have h:=Ou v (k:=i+1) (by omega);simpa [show i+1-1=i by omega,show i+1+1=i+2 by omega,show i+2+0-1=i+1 by omega,sq] using h
     | succ d p=>
      have ih':=p (by omega);have b:=Ou v (k:=i+2+d) (by omega);have n:i+2+d-1=i+1+d:=(by omega);have q:i+2+d+1=i+2+(d+1):=(by omega);have r:i+2+(d+1)-1=i+2+d:=(by omega);rw[n,q]at b;rw[n]at ih';rw[r];have e:0< F v (i+2+d):=(Ac v (i+2+d)).mpr (by omega);have f:=mul_le_mul_of_nonneg_right ih' (Gd v (i+2+(d+1)));have g:=mul_le_mul_of_nonneg_left b (Gd v (i+1));have c:F v (i+2+d)*(F v i*F v (i+2+(d+1)))<=F v (i+2+d)*(F v (i+1)*F v (i+2+d)):=by
       linarith [show F v (i+2+d)^2=F v (i+2+d)*F v (i+2+d) by ring]
      exact le_of_mul_le_mul_left c e
theorem P_log_concave (v j k:ℕ)(hk:1<=k) : P v j (k-1)*P v j (k+1)<=P v j k^2:=by
 have hP:∀ r ≤ k+1,P v j r=∑ i∈Icc (0:ℤ) (k+1),Fz j i*Fz (v-j) (r-i):=by
  intro r hr;unfold P;symm;have m:∑ i∈Icc (0:ℤ) (k+1),Fz j i*Fz (v-j) (r-i)=∑ i∈Icc (0:ℤ) r,Fz j i*Fz (v-j) (r-i):=by
   symm;apply sum_subset
   . intro x hx;rw[mem_Icc]at hx ⊢;omega
   . intro x hx hnot;rw[mem_Icc]at hx hnot;have h3:(r:ℤ)-x<0:=(by omega);rw[In _ h3,mul_zero]
  rw[m];refine sum_bij (fun (i:ℤ) _=> i.toNat) ?_ ?_ ?_ ?_
  . intro i hi;rw[mem_Icc]at hi;rw[mem_range];omega
  . intro i1 hi1 i2 hi2 h;rw[mem_Icc]at hi1 hi2;omega
  . intro i hi;rw[mem_range]at hi;exact ⟨(i:ℤ),by rw[mem_Icc];omega,by simp⟩
  . intro i hi;rw[mem_Icc]at hi;have y:(r:ℤ)-i=((r-i.toNat:ℕ):ℤ):=(by omega);rw[y,Ov];unfold Fz;simp[hi.1]
 rw[hP (k-1) (by omega),hP (k+1) (by omega),hP k (by omega),sq];set S:=Icc (0:ℤ) (k+1);have z:(∑ i∈S,Fz j i*Fz (v-j) ((k:ℤ)-i))*(∑ t∈S,Fz j t*Fz (v-j) ((k:ℤ)-t)) -
  (∑ i∈S,Fz j i*Fz (v-j) (((k-1:ℕ):ℤ)-i))*
  (∑ t∈S,Fz j t*Fz (v-j) (((k+1:ℕ):ℤ)-t))=
  ∑ s∈Icc (0:ℤ) (2*(k+1)),∑ i∈Icc (-1:ℤ) (s+1),(Fz j i*Fz j (s-i))*(Fz (v-j) ((k:ℤ)-i)*Fz (v-j) ((k:ℤ)-(s-i)) -
   Fz (v-j) ((k:ℤ)-(i+1))*Fz (v-j) ((k:ℤ)-(s-(i+1)))):=by
  have h9:((k-1:ℕ):ℤ)=(k:ℤ)-1:=(by omega);have ha:((k+1:ℕ):ℤ)=(k:ℤ)+1:=(by omega);rw[h9,ha];have n:(∑ i∈S,Fz j i*Fz (v-j) ((k:ℤ)-i))*(∑ t∈S,Fz j t*Fz (v-j) ((k:ℤ)-t))=∑ p∈S ×ˢ S,Fz j p.1*Fz (v-j) ((k:ℤ)-p.1)*(Fz j p.2*Fz (v-j) ((k:ℤ)-p.2)):=by
   rw[sum_mul_sum,<- sum_product']
  have q:(∑ i∈S,Fz j i*Fz (v-j) ((k:ℤ)-1 - i))*(∑ t∈S,Fz j t*Fz (v-j) ((k:ℤ)+1-t))=∑ p∈S ×ˢ S,Fz j p.1*Fz (v-j) ((k:ℤ)-1 - p.1)*(Fz j p.2*Fz (v-j) ((k:ℤ)+1-p.2)):=by
   rw[sum_mul_sum,<- sum_product']
  rw[n,q,<- sum_sub_distrib]
  have h4:∑ p∈S ×ˢ S,(Fz j p.1*Fz (v-j) ((k:ℤ)-p.1)*(Fz j p.2*Fz (v-j) ((k:ℤ)-p.2)) -
   Fz j p.1*Fz (v-j) ((k:ℤ)-1 - p.1)*(Fz j p.2*Fz (v-j) ((k:ℤ)+1-p.2)))=
   ∑ s∈Icc (0:ℤ) (2*(k+1)),∑ p∈(S ×ˢ S).filter (fun p=> p.1+p.2=s),(Fz j p.1*Fz j p.2)*(Fz (v-j) ((k:ℤ)-p.1)*Fz (v-j) ((k:ℤ)-p.2) -
    Fz (v-j) ((k:ℤ)-(p.1+1))*Fz (v-j) ((k:ℤ)-(p.2-1))):=by
   rw[<- sum_fiberwise_of_maps_to (g:=fun p:ℤ × ℤ=> p.1+p.2)
    (t:=Icc (0:ℤ) (2*(k+1)))]
   . apply sum_congr rfl;intro s _;apply sum_congr rfl;intro p _;have e1:(k:ℤ)-1 - p.1=(k:ℤ)-(p.1+1):=(by ring);have e2:(k:ℤ)+1-p.2=(k:ℤ)-(p.2-1):=(by ring);rw[e1,e2];ring
   . intro p hp;rw[mem_product]at hp;obtain ⟨hp1,hp2⟩:=hp;rw[mem_Icc]at hp1 hp2 ⊢;omega
  rw[h4];apply sum_congr rfl;intro s hs;rw[mem_Icc]at hs;refine sum_bij_ne_zero (fun p _ _=> p.1) ?_ ?_ ?_ ?_
  . intro p hp _;rw[mem_filter,mem_product]at hp;obtain ⟨⟨hp1,hp2⟩,heqs⟩:=hp;rw[mem_Icc]at hp1 hp2 ⊢;omega
  . intro p1 hp1 _ p2 hp2 _ h;rw[mem_filter]at hp1 hp2;ext
    . exact h
    . omega
  . intro i hi hnz;rw[mem_Icc]at hi;have hb:0<=i:=by
     by_contra h;push Not at h;exact hnz (by rw[In _ h];ring)
    have h5:0<=s-i:=by
     by_contra h;push Not at h;exact hnz (by rw[In _ h];ring)
    have hc:i<=k+1:=by
     by_contra h;push Not at h;have y:(k:ℤ)-i<0:=(by omega);have h2:(k:ℤ)-(i+1)<0:=(by omega);exact hnz (by rw[In _ y,In _ h2];ring)
    have h6:s-i<=k+1:=by
     by_contra h;push Not at h;have y:(k:ℤ)-(s-i)<0:=(by omega);have h2:(k:ℤ)-(s-(i+1))<0:=(by omega);exact hnz (by rw[In _ y,In _ h2];ring)
    refine ⟨(i,s-i),?_,?_,rfl⟩
    . rw[mem_filter,mem_product];exact ⟨⟨mem_Icc.mpr ⟨hb,hc⟩,mem_Icc.mpr ⟨h5,h6⟩⟩,by ring⟩
    . simpa [show s-i - 1=s-(i+1) by ring] using hnz
  . intro p hp _;rw[mem_filter]at hp;have e1:s-p.1=p.2:=(by omega);have e2:s-(p.1+1)=p.2-1:=(by omega);rw[e1,e2]
 suffices hnonneg:0<=∑ s∈Icc (0:ℤ) (2*(k+1)),∑ i∈Icc (-1:ℤ) (s+1),(Fz j i*Fz j (s-i))*(Fz (v-j) ((k:ℤ)-i)*Fz (v-j) ((k:ℤ)-(s-i)) -
  Fz (v-j) ((k:ℤ)-(i+1))*Fz (v-j) ((k:ℤ)-(s-(i+1)))) by
  linarith [z]
 apply sum_nonneg;intro s hs;rw[mem_Icc]at hs;set f:ℤ->ℤ:=fun i=> Fz j i*Fz j (s-i);set g:ℤ->ℤ:=fun i=> Fz (v-j) ((k:ℤ)-i)*Fz (v-j) ((k:ℤ)-(s-i));have u:f (s+1)=0:=by
  simp only[f];rw[In j (by omega:s-(s+1)<0),mul_zero]
 have w:∀ i,f (s-i)=f i:=fun i=> by
  simp only[f,show s-(s-i)=i by ring,mul_comm]
 have d:∀ i,g (s-i)=g i:=fun i=> by
  simp only[g,show s-(s-i)=i by ring,mul_comm]
 have l:∑ i∈Icc (-1:ℤ) (s+1),f i*(g i-g (i+1))=∑ i∈Icc (-1:ℤ) s,f i*(g i-g (i+1)):=by
  symm;apply sum_subset
  . intro x hx;rw[mem_Icc]at hx ⊢;omega
  . intro x hx hnot;rw[mem_Icc]at hx hnot;have h0:x=s+1:=(by omega);rw[h0,u,zero_mul]
 rw[l];have e:∑ i∈Icc (-1:ℤ) s,f i*(g i-g (i+1))=∑ i∈Icc (-1:ℤ) s,f (i+1)*(g (i+1)-g i):=by
  refine sum_bij (fun i _=> s-1 - i) ?_ ?_ ?_ ?_
  . intro i hi;rw[mem_Icc]at hi ⊢;omega
  . intro i1 _ i2 _ h;omega
  . intro i hi;rw[mem_Icc]at hi;exact ⟨s-1 - i,mem_Icc.mpr (by omega),by omega⟩
  . intro i _;have y:s-1 - i+1=s-i:=(by ring);have h2:s-1 - i=s-(i+1):=(by ring);rw[y,h2,w,d,d]
 have h8:2*∑ i∈Icc (-1:ℤ) s,f i*(g i-g (i+1))=∑ i∈Icc (-1:ℤ) s,(f (i+1)-f i)*(g (i+1)-g i):=by
  calc 2*∑ i∈Icc (-1:ℤ) s,f i*(g i-g (i+1))
        =(∑ i∈Icc (-1:ℤ) s,f i*(g i-g (i+1)))+(∑ i∈Icc (-1:ℤ) s,f (i+1)*(g (i+1)-g i)):=by rw[<- e];ring
   _=∑ i∈Icc (-1:ℤ) s,(f (i+1)-f i)*(g (i+1)-g i):=by
    rw[<- sum_add_distrib];apply sum_congr rfl;intro i _;ring
 suffices hpos2:0<=∑ i∈Icc (-1:ℤ) s,(f (i+1)-f i)*(g (i+1)-g i) by
  linarith
 apply sum_nonneg;intro i _
 by_cases hmid:2*i+1< s
 . have b:f i<=f (i+1):=by
    simpa only[f,show s-i - 1=s-(i+1) by ring] using V9 j (by omega:i+2<=s-i)
   have c:g i<=g (i+1):=by
    have a:=V9 (v-j) (i:=(k:ℤ)-(s-i)) (j:=(k:ℤ)-i) (by omega);have e1:(k:ℤ)-(s-i)+1=(k:ℤ)-(s-(i+1)):=(by ring);have e2:(k:ℤ)-i - 1=(k:ℤ)-(i+1):=(by ring);rw[e1,e2]at a;simp only[g];linarith
   exact mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
 . by_cases heq:2*i+1=s
   . have e1:s-i=i+1:=(by omega);have e2:s-(i+1)=i:=(by omega);have h7:f (i+1)=f i:=(by simp only[f,e1,e2,mul_comm]);rw[h7,sub_self,zero_mul]
   . have b:f (i+1)<=f i:=by
      have a:=V9 j (i:=s-(i+1)) (j:=i+1) (by omega);have e1:s-(i+1)+1=s-i:=(by ring);have e2:i+1-1=i:=(by ring);rw[e1,e2]at a;simp only[f];linarith
     have c:g (i+1)<=g i:=by
      have a:=V9 (v-j) (i:=(k:ℤ)-(i+1)) (j:=(k:ℤ)-(s-(i+1))) (by omega);have e1:(k:ℤ)-(i+1)+1=(k:ℤ)-i:=(by ring);have e2:(k:ℤ)-(s-(i+1))-1=(k:ℤ)-(s-i):=(by ring);rw[e1,e2]at a;simp only[g];linarith
     exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr b) (sub_nonpos.mpr c)
lemma Ss (v j k:ℕ)(a:j<=v):P v j k=P v (v-j) k:=by
 unfold P;rw[<- sum_range_reflect (fun i=> F (v-j) i*F (v-(v-j)) (k-i)) (k+1)];apply sum_congr rfl;intro i hi;rw[mem_range]at hi;have b:k+1-1 - i=k-i:=(by omega);have c:k-(k-i)=i:=(by omega);have d:v-(v-j)=j:=(by omega);rw[b,c,d,mul_comm]
lemma Yf (v j k:ℕ)(a:j<=v):N v j k=N v (v-j) k:=by
 unfold N shift;simp only[Ss v j _ a]
lemma J1 (v j k:ℕ):0<=P v j k:=sum_nonneg fun _ _=> mul_nonneg (Gd _ _) (Gd _ _)
lemma R2 {v j:ℕ}(a:j<=2)(k:ℕ):P v j k=F (v-j) k:=by
 unfold P;rw[sum_eq_single 0]
 . simp[I3]
 . intro i _ hi;rw[I4 a,if_neg hi,zero_mul]
 . intro h0;exfalso;exact h0 (mem_range.mpr (Nat.succ_pos k))
lemma Yt {v:ℕ}(k:ℕ):P v 3 k=F (v-3) k:=by
 unfold P;rw[sum_eq_single 0]
 . simp[I3]
 . intro i _ hi;rw[G4 (by omega) (by omega),zero_mul]
 . intro h0;exfalso;exact h0 (mem_range.mpr (Nat.succ_pos k))
lemma Vq {v j:ℕ}(a:j+3<=v)(k:ℕ) : P v j k-shift (P v j) 1 k= P (v-1) j k-C (v-j - 3)*shift (F j) (v-j - 2) k:=by
 have c:∀ i ≤ k,F j i*(F (v-j) (k-i)-shift (F (v-j)) 1 (k-i))=F j i*F (v-1 - j) (k-i) -
  if k-i=v-j - 2 then C (v-j - 3)*F j i else 0:=by
  intro i _;have h:=O3 (v:=v-j) (by omega) (k-i);have e:v-j - 1=v-1 - j:=(by omega);rw[e]at h;rw[h];split_ifs<;> ring
 have f:shift (P v j) 1 k=∑ i∈range (k+1),F j i*shift (F (v-j)) 1 (k-i):=by
  rcases k with _ | k
  . simp[shift]
  . simp only[shift,Nat.succ_le_succ_iff,Nat.zero_le,↓reduceIte,Nat.add_sub_cancel,P];symm;rw[sum_range_succ];have d:F j (k+1)*(if 1<=k+1-(k+1) then F (v-j) (k+1-(k+1)-1) else 0)=0:=by
     simp
    rw[d,add_zero];apply sum_congr rfl;intro i hi;rw[mem_range]at hi;have g:1<=k+1-i:=(by omega);have l:k+1-i - 1=k-i:=(by omega);simp[g,l]
 rw[f];unfold P;rw[<- sum_sub_distrib];have b:∑ i∈range (k+1),(F j i*F (v-j) (k-i)-F j i*shift (F (v-j)) 1 (k-i))=∑ i∈range (k+1),(F j i*F (v-1 - j) (k-i)-if k-i=v-j - 2 then C (v-j - 3)*F j i else 0):=by
  apply sum_congr rfl;intro i hi;rw[mem_range]at hi
  calc F j i*F (v-j) (k-i)-F j i*shift (F (v-j)) 1 (k-i)
        =F j i*(F (v-j) (k-i)-shift (F (v-j)) 1 (k-i)):=by ring
   _=_:=c i (by omega)
 rw[b,sum_sub_distrib];congr 1
 by_cases hk:v-j - 2<=k
 . rw[sum_eq_single (k-(v-j - 2))]
   . have g:k-(k-(v-j - 2))=v-j - 2:=(by omega);simp[shift,hk,g]
   . intro i hi m;rw[mem_range]at hi;have hne':k-i ≠ v-j - 2:=(by omega);simp[hne']
   . intro hnot;exfalso;exact hnot (mem_range.mpr (by omega))
 . rw[sum_eq_zero]
   . simp[shift,hk]
   . intro i hi;rw[mem_range]at hi;have hne':k-i ≠ v-j - 2:=(by omega);simp[hne']
lemma Δ_eq_sub {n j:ℕ}(hjv:j+3<=n)(k:ℕ) : Δ n j k=shift (P (n-1) j) 1 k-C (n-j - 3)*shift (F j) (n-j - 1) k:=by
 rcases k with _ | k
 . unfold Δ shift;have e:¬ (1:ℕ)<=0:=(by omega);have a:¬ (2:ℕ)<=0:=(by omega);have g:¬ n-j - 1<=0:=(by omega);simp[e,a,g]
 . unfold Δ shift;have e:1<=k+1:=(by omega);simp only[e,↓reduceIte,Nat.add_sub_cancel];have b:=Vq hjv k;have c:(if 2<=k+1 then P n j (k+1-2) else 0)=shift (P n j) 1 k:=by
    unfold shift
    by_cases hk:1<=k
    . have a:2<=k+1:=(by omega);have f:k+1-2=k-1:=(by omega);simp[hk,a,f]
    . have a:¬ 2<=k+1:=(by omega);simp[hk,a]
   have d:(if n-j - 1<=k+1 then F j (k+1-(n-j - 1)) else 0)=shift (F j) (n-j - 2) k:=by
    unfold shift
    by_cases hk:n-j - 2<=k
    . have a:n-j - 1<=k+1:=(by omega);have f:k+1-(n-j - 1)=k-(n-j - 2):=(by omega);simp[hk,a,f]
    . have a:¬ n-j - 1<=k+1:=(by omega);simp[hk,a]
   rw[c,d];exact b
lemma Ad (n j:ℕ)(b:3<=j)(a:j+3<=n)(r:ℕ) : P n j r-P n (j+1) r= C (j-2)*shift (F (n-j)) (j-1) r-C (n-j - 3)*shift (F (j+1)) (n-j - 2) r:=by
 have p:=Vq (v:=n+1) (j:=j+1) (by omega) r;have g:=Vq (v:=n+1) (j:=n-j) (by omega) r;rw[Ss (n+1) (n-j) r (by omega)]at g;have c:n+1-(n-j)=j+1:=(by omega);have e:n+1-1=n:=(by omega);rw[c,e]at g;rw[Ss n (n-j) r (by omega)]at g;have f:n-(n-j)=j:=(by omega);rw[f]at g;have d:shift (P (n+1) (n-j)) 1 r=shift (P (n+1) (j+1)) 1 r:=by
  unfold shift;split_ifs
  . rw[Ss (n+1) (n-j) _ (by omega),c]
  . rfl
 rw[d]at g;have h:n+1-1=n:=(by omega);have i:n+1-(j+1)-3=n-j - 3:=(by omega);have k:n+1-(j+1)-2=n-j - 2:=(by omega);have l:j+1-3=j-2:=(by omega);have m:j+1-2=j-1:=(by omega);rw[h,i,k]at p;rw[l,m]at g;linarith
lemma Ae {n j r:ℕ}(c:3<=j)(e:2*j+1<=n)(f:r<=n-6) : P n (j+1) r<=P n j r:=by
 have s:=Ad n j c (by omega) r
 suffices h:C (n-j - 3)*shift (F (j+1)) (n-j - 2) r<=C (j-2)*shift (F (n-j)) (j-1) r by linarith
 unfold shift
 by_cases hcond:n-j - 2<=r
 . have g:j-1<=r:=(by omega);simp only[hcond,g,↓reduceIte];set a:=j-2;set b:=n-j - 3;set d:=n-4 - r;have l:a<=b:=(by omega);have m:d<=a:=(by omega);have i:r-(n-j - 2)=a-d:=(by omega);have k:r-(j-1)=b-d:=(by omega);have p:j+1=a+3:=(by omega);have q:n-j=b+3:=(by omega);rw[i,k,p,q];exact Xp l m
 . simp only[hcond,↓reduceIte,mul_zero];split_ifs
   . exact mul_nonneg (Ie _) (Gd _ _)
   . simp
lemma Ar {n j r:ℕ}(a:3<=j)(b:j+3<=n):P n j r<=F (n-3) r:=by
 wlog h2j:2*j<=n generalizing j
 . rw[Ss n j r (by omega)];exact this (by omega) (by omega) (by omega)
 by_cases hr:n-6< r
 . have c:P n j r=0:=by
    unfold P;apply sum_eq_zero;intro i hi;rw[mem_range]at hi
    by_cases hi1:j-3< i
    . rw[G4 a hi1,zero_mul]
    . rw[G4 (by omega) (by omega:n-j - 3< r-i),mul_zero]
   rw[c];exact Gd _ _
 . push Not at hr;obtain ⟨d,rfl⟩:∃ d,j=3+d:=⟨j-3,by omega⟩
   induction d with
   | zero=> simp[Yt]
   | succ d ih=>
    calc P n (3+(d+1)) r<=P n (3+d) r:=Ae (j:=3+d) (by omega) (by omega) hr
     _<=F (n-3) r:=ih (by omega) (by omega) (by omega)
lemma Yu:∀ n∈Icc 3 17,∀ k∈Icc 1 (n-2),∀ j∈Icc 2 (n/2), N n j (k-1)*N n j (k+1)<=N n j k^2:=by
 decide
abbrev P1:=List ℤ
abbrev P2:=List P1
abbrev P3:=List P2
abbrev P4:=List P3
def e1 (x:ℤ):P1->ℤ | []=>0 | a::p=>a+x*e1 x p
def G0:P1->P1->P1 | [],q=>q | p,[]=>p | a::p,b::q=>(a+b)::G0 p q
def B3:P1->P1 | []=>[] | a::p=>(-a)::B3 p
def Z (p q:P1):P1:=G0 p (B3 q)
def Bf (c:ℤ):P1->P1 | []=>[] | a::p=>(c*a)::Bf c p
def W:P1->P1->P1 | [],_=>[] | a::p,q=>G0 (Bf a q) (0::W p q)
def Gp (p:P1):ℕ->P1 | 0=>[1] | k+1=>W p (Gp p k)
def Bp (p:P1):Bool:=p.all fun c=>decide (0<=c)
def At:P1->Bool | []=>true | a::p=>decide (a=0)&&At p
lemma Gb (x c:ℤ):e1 x [c]=c:=by simp[e1]
lemma Gc (x:ℤ):e1 x [0,1]=x:=by simp[e1]
lemma Yv (x:ℤ):∀{p:P1},At p=true->e1 x p=0
 | [],_=>rfl | a::p,h=>by simp only[At,Bool.and_eq_true,decide_eq_true_eq]at h;simp[e1,h.1,Yv x h.2]
lemma G7 (x:ℤ):∀p q,e1 x (G0 p q)=e1 x p+e1 x q
 | [],q=>by simp[G0,e1] | a::p,[]=>by simp[G0,e1] | a::p,b::q=>by simp[G0,e1,G7 x p q];ring
lemma Bg (x:ℤ):∀p,e1 x (B3 p)=-e1 x p
 | []=>by simp[B3,e1] | a::p=>by simp[B3,e1,Bg x p];ring
lemma G9 (x:ℤ)(p q:P1):e1 x (Z p q)=e1 x p-e1 x q:=by rw[Z,G7,Bg,sub_eq_add_neg]
lemma Br (x c:ℤ):∀p,e1 x (Bf c p)=c*e1 x p
 | []=>by simp[Bf,e1] | a::p=>by simp[Bf,e1,Br x c p];ring
lemma G8 (x:ℤ):∀p q,e1 x (W p q)=e1 x p*e1 x q
 | [],_=>by simp[W,e1] | a::p,q=>by simp[W,e1,G7,Br,G8 x p q];ring
lemma Gh (x:ℤ)(p:P1):∀k,e1 x (Gp p k)=e1 x p^k
 | 0=>by simp[Gp,e1] | k+1=>by simp[Gp,G8,Gh x p k,pow_succ']
lemma Gu {x:ℤ}(hx:0<=x):∀{p:P1},Bp p=true->0<=e1 x p
 | [],_=>le_rfl | a::p,h=>by simp only[Bp,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]at h;exact add_nonneg h.1 (mul_nonneg hx (Gu hx h.2))
def e2 (x y:ℤ):P2->ℤ | []=>0 | a::p=>e1 x a+y*e2 x y p
def J:P2->P2->P2 | [],q=>q | p,[]=>p | a::p,b::q=>G0 a b::J p q
def Af:P2->P2 | []=>[] | a::p=>B3 a::Af p
def V (p q:P2):P2:=J p (Af q)
def Bh (c:P1):P2->P2 | []=>[] | a::p=>W c a::Bh c p
def I:P2->P2->P2 | [],_=>[] | a::p,q=>J (Bh a q) ([]::I p q)
def G6 (p:P2):ℕ->P2 | 0=>[[1]] | k+1=>I p (G6 p k)
def Ry:P2->P2
 | []=>[]
 | a::p=>match Ry p with | []=>if At a then [] else [a] | q=>a::q
def Yw (p:P2):Bool:=p.all Bp
lemma Gq (x y c:ℤ):e2 x y [[c]]=c:=by simp[e2,e1]
lemma Gw (x y:ℤ):e2 x y [[0,1]]=x:=by simp[e2,e1]
lemma Gx (x y:ℤ):e2 x y [[],[1]]=y:=by simp[e2,e1]
lemma Gj (x y:ℤ):∀p q,e2 x y (J p q)=e2 x y p+e2 x y q
 | [],q=>by simp[J,e2] | a::p,[]=>by simp[J,e2] | a::p,b::q=>by simp[J,e2,G7,Gj x y p q];ring
lemma Au (x y:ℤ):∀p,e2 x y (Af p)=-e2 x y p
 | []=>by simp[Af,e2] | a::p=>by simp[Af,e2,Bg,Au x y p];ring
lemma Ga (x y:ℤ)(p q:P2):e2 x y (V p q)=e2 x y p-e2 x y q:=by rw[V,Gj,Au,sub_eq_add_neg]
lemma Bt (x y:ℤ)(c:P1):∀p,e2 x y (Bh c p)=e1 x c*e2 x y p
 | []=>by simp[Bh,e2] | a::p=>by simp[Bh,e2,G8,Bt x y c p];ring
lemma Gk (x y:ℤ):∀p q,e2 x y (I p q)=e2 x y p*e2 x y q
 | [],_=>by simp[I,e2] | a::p,q=>by simp[I,e2,e1,Gj,Bt,Gk x y p q];ring
lemma Gr (x y:ℤ)(p:P2):∀k,e2 x y (G6 p k)=e2 x y p^k
 | 0=>by simp[G6,e2,e1] | k+1=>by simp[G6,Gk,Gr x y p k,pow_succ']
lemma Y8 (x y:ℤ):∀p:P2,e2 x y (Ry p)=e2 x y p
 | []=>rfl
 | a::p=>by
  have ih:=Y8 x y p;simp only[Ry]
  cases hq:Ry p with
  | nil=>rw[hq]at ih;simp only[e2]at ih;split_ifs with hz;simp[e2,Yv x hz,<- ih];simp[e2,<- ih]
  | cons b qs=>rw[hq]at ih;dsimp only[e2];rw[<- ih];rfl
lemma Io {x y:ℤ}(hx:0<=x)(hy:0<=y):∀{p:P2},Yw p=true->0<=e2 x y p
 | [],_=>le_rfl | a::p,h=>by simp only[Yw,List.all_cons,Bool.and_eq_true]at h;exact add_nonneg (Gu hx h.1) (mul_nonneg hy (Io hx hy h.2))
def e3 (x y z:ℤ):P3->ℤ | []=>0 | a::p=>e2 x y a+z*e3 x y z p
def G3:P3->P3->P3 | [],q=>q | p,[]=>p | a::p,b::q=>J a b::G3 p q
def B5:P3->P3 | []=>[] | a::p=>Af a::B5 p
def G5 (p q:P3):P3:=G3 p (B5 q)
def Bi (c:P2):P3->P3 | []=>[] | a::p=>I c a::Bi c p
def G2:P3->P3->P3 | [],_=>[] | a::p,q=>G3 (Bi a q) ([]::G2 p q)
def J2 (p:P3):ℕ->P3 | 0=>[[[1]]] | k+1=>G2 p (J2 p k)
def By (p:P3):Bool:=p.all Yw
lemma Ow (x y z c:ℤ):e3 x y z [[[c]]]=c:=by simp[e3,e2,e1]
lemma Rz (x y z:ℤ):e3 x y z [[[0,1]]]=x:=by simp[e3,e2,e1]
lemma Va (x y z:ℤ):e3 x y z [[[],[1]]]=y:=by simp[e3,e2,e1]
lemma Kb (x y z:ℤ):e3 x y z [[],[[1]]]=z:=by simp[e3,e2,e1]
lemma J4 (x y z:ℤ):∀p q,e3 x y z (G3 p q)=e3 x y z p+e3 x y z q
 | [],q=>by simp[G3,e3] | a::p,[]=>by simp[G3,e3] | a::p,b::q=>by simp[G3,e3,Gj,J4 x y z p q];ring
lemma Bj (x y z:ℤ):∀p,e3 x y z (B5 p)=-e3 x y z p
 | []=>by simp[B5,e3] | a::p=>by simp[B5,e3,Au,Bj x y z p];ring
lemma It (x y z:ℤ)(p q:P3):e3 x y z (G5 p q)=e3 x y z p-e3 x y z q:=by rw[G5,J4,Bj,sub_eq_add_neg]
lemma Bu (x y z:ℤ)(c:P2):∀p,e3 x y z (Bi c p)=e2 x y c*e3 x y z p
 | []=>by simp[Bi,e3] | a::p=>by simp[Bi,e3,Gk,Bu x y z c p];ring
lemma O7 (x y z:ℤ):∀p q,e3 x y z (G2 p q)=e3 x y z p*e3 x y z q
 | [],_=>by simp[G2,e3] | a::p,q=>by simp[G2,e3,e2,J4,Bu,O7 x y z p q];ring
lemma R3 (x y z:ℤ)(p:P3):∀k,e3 x y z (J2 p k)=e3 x y z p^k
 | 0=>by simp[J2,e3,e2,e1] | k+1=>by simp[J2,O7,R3 x y z p k,pow_succ']
lemma Vr {x y z:ℤ}(hx:0<=x)(hy:0<=y)(hz:0<=z):∀{p:P3},By p=true->0<=e3 x y z p
 | [],_=>le_rfl | a::p,h=>by simp only[By,List.all_cons,Bool.and_eq_true]at h;exact add_nonneg (Io hx hy h.1) (mul_nonneg hz (Vr hx hy hz h.2))
def e4 (w x y z:ℤ):P4->ℤ | []=>0 | a::p=>e3 w x y a+z*e4 w x y z p
def Gf:P4->P4->P4 | [],q=>q | p,[]=>p | a::p,b::q=>G3 a b::Gf p q
def Bk:P4->P4 | []=>[] | a::p=>B5 a::Bk p
def Ox (p q:P4):P4:=Gf p (Bk q)
def Bl (c:P3):P4->P4 | []=>[] | a::p=>G2 c a::Bl c p
def Gi:P4->P4->P4 | [],_=>[] | a::p,q=>Gf (Bl a q) ([]::Gi p q)
def Vt (p:P4):ℕ->P4 | 0=>[[[[1]]]] | k+1=>Gi p (Vt p k)
def D0 (p:P4):Bool:=p.all By
lemma Av (w x y z c:ℤ):e4 w x y z [[[[c]]]]=c:=by simp[e4,e3,e2,e1]
lemma Aw (w x y z:ℤ):e4 w x y z [[[[0,1]]]]=w:=by simp[e4,e3,e2,e1]
lemma Ax (w x y z:ℤ):e4 w x y z [[[[],[1]]]]=x:=by simp[e4,e3,e2,e1]
lemma Ay (w x y z:ℤ):e4 w x y z [[[],[[1]]]]=y:=by simp[e4,e3,e2,e1]
lemma Az (w x y z:ℤ):e4 w x y z [[],[[[1]]]]=z:=by simp[e4,e3,e2,e1]
lemma X0 (w x y z:ℤ):∀p q,e4 w x y z (Gf p q)=e4 w x y z p+e4 w x y z q
 | [],q=>by simp[Gf,e4] | a::p,[]=>by simp[Gf,e4] | a::p,b::q=>by simp[Gf,e4,J4,X0 w x y z p q];ring
lemma Bv (w x y z:ℤ):∀p,e4 w x y z (Bk p)=-e4 w x y z p
 | []=>by simp[Bk,e4] | a::p=>by simp[Bk,e4,Bj,Bv w x y z p];ring
lemma Kx (w x y z:ℤ)(p q:P4):e4 w x y z (Ox p q)=e4 w x y z p-e4 w x y z q:=by rw[Ox,X0,Bv,sub_eq_add_neg]
lemma Bw (w x y z:ℤ)(c:P3):∀p,e4 w x y z (Bl c p)=e3 w x y c*e4 w x y z p
 | []=>by simp[Bl,e4] | a::p=>by simp[Bl,e4,O7,Bw w x y z c p];ring
lemma Y9 (w x y z:ℤ):∀p q,e4 w x y z (Gi p q)=e4 w x y z p*e4 w x y z q
 | [],_=>by simp[Gi,e4] | a::p,q=>by simp[Gi,e4,e3,X0,Bw,Y9 w x y z p q];ring
lemma Yg (w x y z:ℤ)(p:P4):∀k,e4 w x y z (Vt p k)=e4 w x y z p^k
 | 0=>by simp[Vt,e4,e3,e2,e1] | k+1=>by simp[Vt,Y9,Yg w x y z p k,pow_succ']
lemma Um {w x y z:ℤ}(hw:0<=w)(hx:0<=x)(hy:0<=y)(hz:0<=z):∀{p:P4},D0 p=true->0<=e4 w x y z p
 | [],_=>le_rfl | a::p,h=>by simp only[D0,List.all_cons,Bool.and_eq_true]at h;exact add_nonneg (Vr hw hx hy h.1) (mul_nonneg hz (Um hw hx hy hz h.2))
def Gy (x u v:ℤ):List P1->ℤ
 | []=>0 | [c]=>e1 x c | c::d::cs=>e1 x c*v^(cs.length+1)+u*Gy x u v (d::cs)
lemma Ya (x u v:ℤ):∀cs:List P1,cs≠[]->Gy x u v ([]::cs)=u*Gy x u v cs
 | [],h=>absurd rfl h | d::cs,_=>by simp[Gy,e1]
lemma Yb (x u v:ℤ):∀cs:List P1,Gy x u v (cs++[[]])=v*Gy x u v cs
 | []=>by simp[Gy,e1] | [c]=>by simp[Gy,e1];ring
 | c::d::cs=>by have ih:=Yb x u v (d::cs);simp only[List.cons_append]at ih ⊢;simp only[Gy,List.length_append,List.length_singleton,ih];ring
lemma Ha:∀p q:P2,p.length=q.length->(J p q).length=p.length
 | [],[],_=>rfl | a::p,b::q,h=>by simp only[List.length_cons,Nat.succ.injEq]at h;simp[J,Ha p q h]
lemma Un (x u v:ℤ):∀p q:P2,p.length=q.length->Gy x u v (J p q)=Gy x u v p+Gy x u v q
 | [],[],_=>by simp[J,Gy] | [a],[b],_=>by simp[J,Gy,G7]
 | a::a'::p,b::b'::q,h=>by
  simp only[List.length_cons,Nat.succ.injEq]at h;have ih:=Un x u v (a'::p) (b'::q) (by simp[h])
  simp only[J]at ih ⊢;simp only[Gy,G7,Ha p q h,ih,h];ring
lemma Yc (x u v:ℤ)(L:P1):∀cs:List P1,Gy x u v (cs.map (W L))=e1 x L*Gy x u v cs
 | []=>by simp[Gy] | [c]=>by simp[Gy,G8]
 | c::d::cs=>by have ih:=Yc x u v L (d::cs);simp only[List.map_cons]at ih ⊢;simp only[Gy,List.length_map,G8,ih];ring
def X4 (cs:List P1):List P1:=J ([]::cs) (cs++[[]])
lemma Ag (a:List P1):(X4 a).length=a.length+1:=by dsimp only[X4];rw[Ha _ _ (by simp),List.length_cons]
lemma Yh (x u v:ℤ)(a:List P1)(h:a≠[]):Gy x u v (X4 a)=(u+v)*Gy x u v a:=by
 dsimp only[X4];rw[Un _ _ _ _ _ (by simp),Ya _ _ _ _ h,Yb];ring
def Oy (cs:List P1):ℕ->List P1 | 0=>cs | k+1=>X4 (Oy cs k)
lemma R4 (cs:List P1):∀k,(Oy cs k).length=cs.length+k
 | 0=>by simp[Oy] | k+1=>by simp[Oy,Ag,R4 cs k];omega
lemma Hb (x u v:ℤ)(a:List P1)(b:a≠[]):∀k,Gy x u v (Oy a k)=(u+v)^k*Gy x u v a
 | 0=>by simp[Oy]
 | k+1=>by
  have hne:Oy a k≠[]:=by intro h;have c:=R4 a k;rw[h]at c;cases a with | nil=>exact b rfl | cons _ _=>simp at c;omega
  simp only[Oy,Yh x u v _ hne,Hb x u v a b k,pow_succ'];ring
def Vs (L:P1):P2->List P1
 | []=>[] | [a]=>[a] | a::d::p=>J (Oy [a] (p.length+1)) ([]::(Vs L (d::p)).map (W L))
lemma Uo (L:P1):∀p:P2,(Vs L p).length=p.length
 | []=>rfl | [a]=>rfl
 | a::d::p=>by
  simp only[Vs];have h1:(Oy [a] (p.length+1)).length=p.length+2:=by rw[R4];simp;omega
  have b:([]::(Vs L (d::p)).map (W L)).length=p.length+2:=by simp[Uo L (d::p)]
  rw[Ha _ _ (by omega),h1];simp
lemma Hc (x u v:ℤ)(L:P1)(b:u+v=e1 x L):∀p:P2,p≠[]->Gy x u v (Vs L p)=e1 x L^(p.length-1)*e2 x u p
 | [],h=>absurd rfl h | [a],_=>by simp[Vs,Gy,e2]
 | a::d::p,_=>by
  have h1:(Oy [a] (p.length+1)).length=p.length+2:=by rw[R4];simp;omega
  have e:([]::(Vs L (d::p)).map (W L)).length=p.length+2:=by simp[Uo L (d::p)]
  have c:(Vs L (d::p)).map (W L)≠[]:=by intro hc;have:=congrArg List.length hc;simp[Uo]at this
  simp only[Vs,List.length_cons,Nat.add_sub_cancel];rw[Un _ _ _ _ _ (by omega)]
  rw[Hb _ _ _ [a] (by simp),b,Ya _ _ _ _ c,Yc,Hc x u v L b (d::p) (by simp)]
  simp only[Gy,e2,List.length_cons,Nat.add_sub_cancel];ring
lemma Yd {x u v:ℤ}(a:0<=x)(b:0<=u)(e:0<=v):∀{cs:List P1},Yw cs=true->0<=Gy x u v cs
 | [],_=>le_rfl | [c],h=>by simp only[Yw,List.all_cons,Bool.and_eq_true]at h;exact Gu a h.1
 | c::d::cs,h=>by
  have h':Bp c=true/\Yw (d::cs)=true:=by simpa only[Yw,List.all_cons,Bool.and_eq_true]using h
  exact add_nonneg (mul_nonneg (Gu a h'.1) (pow_nonneg e _)) (mul_nonneg b (Yd a b e h'.2))
lemma Gg {x u v:ℤ}{L:P1}{p:P2}{d:ℕ}(c:0<=x)(e:0<=u)(f:0<=v)(g:u+v=e1 x L) (a:(Ry p).length=d+1)(b:Yw (Vs L (Ry p))=true):0<=e1 x L^d*e2 x u p:=by
 have i:Ry p≠[]:=by intro h;rw[h]at a;simp at a
 have j:=Yd c e f b;rw[Hc x u v L g (Ry p) i,a,Nat.add_sub_cancel,Y8]at j;exact j
lemma Gl {a b:ℤ}(h:0<=a)(e:a=b):0<=b:=e▸h
def Kc:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[8]])
 let t1:=(V t0 (J [[0,1]] [[3]]))
 let t2:=(J t0 (J [[0,1]] [[3]]))
 let t3:=(V t2 [[6]])
 let t4:=(I (V t1 [[1]]) t3)
 let t5:=(V t2 [[5]])
 let t6:=(V t2 [[4]])
 let t7:=(J (J [[0,1]] [[3]]) [[1]])
 let t8:=(V t0 [[2]])
 let t9:=(I (I (I (I (I (V t1 [[3]]) t3) t5) t6) t7) t8)
 let t10:=(I (I (V t1 [[2]]) t3) t5)
 let t11:=(I (I (I t10 t7) (J [[0,1]] [[3]])) t8)
 let t12:=(V (J [[0,1]] [[3]]) [[1]])
 let t13:=(I (I (I (I t4 t7) (J [[0,1]] [[3]])) t12) t8)
 let t14:=(V t1 [[0]])
 let t15:=(V t2 [[3]])
 (V (G6 (V (J (J (I (I (I (I t4 t5) t6) t7) (J [[0,1]] [[3]])) t9) t11) (I [[2]] t13)) 2) (I (V (J (J (I (I (I (I (I t14 t3) t5) t7) (J [[0,1]] [[3]])) t12) t11) t13) (I [[2]] (I (I (I (I (I t14 t7) (J [[0,1]] [[3]])) t12) (V (J [[0,1]] [[3]]) [[2]])) t8))) (V (J (J (I (I (I t10 t6) t15) t7) (I (I (I (I (I (V t1 [[4]]) t3) t5) t6) t15) t8)) t9) (I [[2]] t11))))
lemma B6 (a b:ℤ)(c:0<=a)(d:0<=b):0<=((a+b+8-(a+3)-1)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+b+8+(a+3)-4)*(a+3+1)*(a+3)+(a+b+8-(a+3)-3)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+b+8+(a+3)-4)*(a+3+1)*(a+b+8-2)+(a+b+8-(a+3)-2)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+3+1)*(a+3)*(a+b+8-2)-2*((a+b+8-(a+3)-1)*(a+b+8+(a+3)-6)*(a+3+1)*(a+3)*(a+3-1)*(a+b+8-2)))^2-((a+b+8-(a+3)-0)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+3+1)*(a+3)*(a+3-1)+(a+b+8-(a+3)-2)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+3+1)*(a+3)*(a+b+8-2)+(a+b+8-(a+3)-1)*(a+b+8+(a+3)-6)*(a+3+1)*(a+3)*(a+3-1)*(a+b+8-2)-2*((a+b+8-(a+3)-0)*(a+3+1)*(a+3)*(a+3-1)*(a+3-2)*(a+b+8-2)))*((a+b+8-(a+3)-2)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+b+8+(a+3)-4)*(a+b+8+(a+3)-3)*(a+3+1)+(a+b+8-(a+3)-4)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+b+8+(a+3)-4)*(a+b+8+(a+3)-3)*(a+b+8-2)+(a+b+8-(a+3)-3)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+b+8+(a+3)-4)*(a+3+1)*(a+b+8-2)-2*((a+b+8-(a+3)-2)*(a+b+8+(a+3)-6)*(a+b+8+(a+3)-5)*(a+3+1)*(a+3)*(a+b+8-2))):=by
 have h:=Io c d (p:=Kc) (by decide);dsimp only[Kc]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Rf:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[8]])
 let t1:=(V t0 (J [[0,1]] [[4]]))
 let t2:=(J t0 (J [[0,1]] [[4]]))
 let t3:=(V t2 [[7]])
 let t4:=(V t2 [[6]])
 let t5:=(V t2 [[5]])
 let t6:=(V t2 [[4]])
 let t7:=(V t2 [[3]])
 let t8:=(J (J [[0,1]] [[4]]) [[1]])
 let t9:=(V (J [[0,1]] [[4]]) [[1]])
 let t10:=(V (J [[0,1]] [[4]]) [[2]])
 let t11:=(V t0 [[2]])
 let t12:=(I (I (V t1 [[1]]) t3) t4)
 (V (G6 (V (I (I (I (I (I (I (V t1 [[2]]) t3) t4) t5) t6) t7) t8) (I (I (I (I (I (I (V t1 [[0]]) t3) t8) (J [[0,1]] [[4]])) t9) t10) t11)) 2) (I (V (I (I (I (I t12 t5) t6) t8) (J [[0,1]] [[4]])) (I (I (I (I (I (I (V t1 [[(-1)]]) t8) (J [[0,1]] [[4]])) t9) t10) (V (J [[0,1]] [[4]]) [[3]])) t11)) (V (I (I (I (I (I (I (V t1 [[3]]) t3) t4) t5) t6) t7) (V t2 [[2]])) (I (I (I (I t12 t8) (J [[0,1]] [[4]])) t9) t11))))
lemma Xr (a b:ℤ)(c:0<=a)(d:0<=b):0<=((a+b+8-(a+4)-2)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+4+1)-(a+b+8-(a+4)-0)*(a+b+8+(a+4)-7)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+b+8-2))^2-((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+4+1)*(a+4)-(a+b+8-(a+4) - -1)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+4-3)*(a+b+8-2))*((a+b+8-(a+4)-3)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+b+8+(a+4)-2)-(a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+4+1)*(a+4)*(a+4-1)*(a+b+8-2)):=by
 have h:=Io c d (p:=Rf) (by decide);dsimp only[Rf]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Rg:P1:=
 let t0:=(Z (G0 [0,1] [18]) [3])
 let t1:=(Z (G0 [0,1] [18]) t0)
 let t2:=(G0 (G0 [0,1] [18]) t0)
 let t3:=(Z t2 [7])
 let t4:=(Z t2 [6])
 let t5:=(Z t2 [5])
 let t6:=(W (W (W (Z t1 [2]) t3) t4) t5)
 let t7:=(Z t2 [4])
 let t8:=(G0 t0 [1])
 let t9:=(W (W (W t6 t7) (Z t2 [3])) t8)
 let t10:=(Z t0 [1])
 let t11:=(Z t0 [2])
 let t12:=(Z (G0 [0,1] [18]) [2])
 (Z (Gp (Z t9 (W (W (W (W (W (W (Z t1 [0]) t3) t8) t0) t10) t11) t12)) 2) (W (Z (W (W (W (W (W (W (Z t1 [1]) t3) t4) t5) t7) t8) t0) (W (W (W (W (W (W (Z t1 [(-1)]) t8) t0) t10) t11) (Z t0 [3])) t12)) (Z t9 (W [2] (W (W (W t6 t8) t0) t12)))))
lemma Xs (x:ℤ)(a:0<=x):0<=((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1)-(x+18-(x+18-3)-0)*(x+18+(x+18-3)-7)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-2))^2-((x+18-(x+18-3)-1)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18-3+1)*(x+18-3)-(x+18-(x+18-3) - -1)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-3 - 3)*(x+18-2))*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1)-2*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2))):=by
 have h:=Gu a (p:=Rg) (by decide);dsimp only[Rg]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Hd:P1:=
 let t0:=(Z (G0 [0,1] [18]) [3])
 let t1:=(Z (G0 [0,1] [18]) t0)
 let t2:=(G0 (G0 [0,1] [18]) t0)
 let t3:=(Z t2 [8])
 let t4:=(Z t2 [7])
 let t5:=(Z t2 [6])
 let t6:=(W (W (W (Z t1 [1]) t3) t4) t5)
 let t7:=(Z t2 [5])
 let t8:=(Z t2 [4])
 let t9:=(G0 t0 [1])
 let t10:=(Z t1 [2])
 let t11:=(W (W (W (W t10 t3) t4) t5) t7)
 let t12:=(Z (G0 [0,1] [18]) [2])
 let t13:=(W (W (W t11 t9) t0) t12)
 let t14:=(Z t0 [1])
 let t15:=(W (W (W (W t6 t9) t0) t14) t12)
 let t16:=(W (W (Z t1 [0]) t3) t4)
 let t17:=(Z t0 [2])
 (Z (Gp (Z (G0 (G0 (W (W (W (W t6 t7) t8) t9) t0) [0]) t13) (W [2] t15)) 2) (W (G0 (Z (G0 (G0 (W (W (W (W (W t16 t5) t7) t9) t0) t14) t13) t15) (W [2] (W (W (W (W (W t16 t9) t0) t14) t17) t12))) (W (W (W (W (W (W (W t10 t9) t0) t14) t17) t12) t0) (Z (G0 [0,1] [18]) [4]))) (Z (G0 (G0 (W (W (W t11 t8) (Z t2 [3])) t9) [0]) [0]) (W [2] t13))))
lemma Ah (x:ℤ)(a:0<=x):0<=((x+18-(x+18-3)-1)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18-3+1)*(x+18-3)+0+(x+18-(x+18-3)-2)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2)-2*((x+18-(x+18-3)-1)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-2)))^2-(((x+18-(x+18-3)-0)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)+(x+18-(x+18-3)-2)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2)+(x+18-(x+18-3)-1)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-2)-2*((x+18-(x+18-3)-0)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-2)))+(x+18-(x+18-3)-2)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-2)*(x+18-3)*(x+18-4))*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1)+0+0-2*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-8)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2))):=by
 have h:=Gu a (p:=Hd) (by decide);dsimp only[Hd]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Rh:P1:=
 let t0:=(Z (G0 [0,1] [18]) [4])
 let t1:=(Z (G0 [0,1] [18]) t0)
 let t2:=(G0 (G0 [0,1] [18]) t0)
 let t3:=(Z t2 [7])
 let t4:=(Z t2 [6])
 let t5:=(W (W (Z t1 [1]) t3) t4)
 let t6:=(Z t2 [5])
 let t7:=(Z t2 [4])
 let t8:=(G0 t0 [1])
 let t9:=(Z (G0 [0,1] [18]) [2])
 let t10:=(W (W (W (W (W (W (Z t1 [3]) t3) t4) t6) t7) t8) t9)
 let t11:=(W (W (W (Z t1 [2]) t3) t4) t6)
 let t12:=(W (W (W t11 t8) t0) t9)
 let t13:=(Z t0 [1])
 let t14:=(W (W (W (W t5 t8) t0) t13) t9)
 let t15:=(W (Z t1 [0]) t3)
 (Z (Gp (Z (G0 (G0 (W (W (W (W t5 t6) t7) t8) t0) t10) t12) (W [2] t14)) 2) (W (Z (G0 (G0 (W (W (W (W (W t15 t4) t6) t8) t0) t13) t12) t14) (W [2] (W (W (W (W (W t15 t8) t0) t13) (Z t0 [2])) t9))) (Z (G0 (G0 (W (W (W t11 t7) (Z t2 [3])) t8) [0]) t10) (W [2] t12))))
lemma Xt (x:ℤ)(a:0<=x):0<=((x+18-(x+18-4)-1)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-4)+(x+18-(x+18-4)-3)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-2)+(x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-2)-2*((x+18-(x+18-4)-1)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18-4+1)*(x+18-4)*(x+18-4 - 1)*(x+18-2)))^2-((x+18-(x+18-4)-0)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-4 - 1)+(x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-2)+(x+18-(x+18-4)-1)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18-4+1)*(x+18-4)*(x+18-4 - 1)*(x+18-2)-2*((x+18-(x+18-4)-0)*(x+18+(x+18-4)-7)*(x+18-4+1)*(x+18-4)*(x+18-4 - 1)*(x+18-4 - 2)*(x+18-2)))*((x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18+(x+18-4)-3)*(x+18-4+1)+0+(x+18-(x+18-4)-3)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-2)-2*((x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-2))):=by
 have h:=Gu a (p:=Rh) (by decide);dsimp only[Rh]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Ri:P1:=
 let t0:=(Z (G0 [0,1] [18]) [4])
 let t1:=(Z (G0 [0,1] [18]) t0)
 let t2:=(G0 (G0 [0,1] [18]) t0)
 let t3:=(Z t2 [7])
 let t4:=(Z t2 [6])
 let t5:=(W (W (Z t1 [1]) t3) t4)
 let t6:=(Z t2 [5])
 let t7:=(Z t2 [4])
 let t8:=(G0 t0 [1])
 let t9:=(Z (G0 [0,1] [18]) [2])
 let t10:=(W (W (W (W (W (W (Z t1 [3]) t3) t4) t6) t7) t8) t9)
 let t11:=(W (W (W (Z t1 [2]) t3) t4) t6)
 let t12:=(W (W (W t11 t8) t0) t9)
 (Z (W [2] (Z (G0 (G0 (W (W (W (W t5 t6) t7) t8) t0) t10) t12) (W [2] (W (W (W (W t5 t8) t0) (Z t0 [1])) t9)))) (Z (G0 (G0 (W (W (W t11 t7) (Z t2 [3])) t8) [0]) t10) (W [2] t12)))
lemma Xu (x:ℤ)(a:0<=x):0<=2*((x+18-(x+18-4)-1)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-4)+(x+18-(x+18-4)-3)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-2)+(x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-2)-2*((x+18-(x+18-4)-1)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18-4+1)*(x+18-4)*(x+18-4 - 1)*(x+18-2)))-((x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18+(x+18-4)-3)*(x+18-4+1)+0+(x+18-(x+18-4)-3)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18+(x+18-4)-4)*(x+18-4+1)*(x+18-2)-2*((x+18-(x+18-4)-2)*(x+18+(x+18-4)-7)*(x+18+(x+18-4)-6)*(x+18+(x+18-4)-5)*(x+18-4+1)*(x+18-4)*(x+18-2))):=by
 have h:=Gu a (p:=Ri) (by decide);dsimp only[Ri]at h;simp only[G7,Gb,G8,G9,Gc]at h;exact h
def O8:P3:=
 let t0:=(G3 [[[],[1]]] (G3 [[],[[1]]] [[[2]]]))
 let t1:=(G3 (G3 [[[0,1]]] t0) [[[2]]])
 let t2:=(G2 [[[2]]] t1)
 let t3:=(G5 t2 t0)
 (G5 (G2 (G2 (G2 (G2 (G2 (G2 (G3 t0 [[[3]]]) (G3 (G3 (G2 t1 (G3 [[],[[1]]] [[[2]]])) t1) t0)) (G3 (G3 [[],[[1]]] [[[2]]]) [[[2]]])) (G3 t0 [[[2]]])) (G5 t3 [[[1]]])) (G5 t3 [[[2]]])) (J2 (G5 t1 (G3 [[],[[1]]] [[[2]]])) 2)) (G2 (G2 (G2 (G2 (G2 (G2 (G3 (G3 [[],[[1]]] [[[2]]]) [[[1]]]) (G3 (G3 (G2 t1 t0) t1) (G2 [[[2]]] t0))) (G3 [[[0,1]]] [[[1]]])) (G3 t0 [[[4]]])) [[[0,1]]]) (G5 (G3 [[],[[1]]] [[[2]]]) [[[1]]])) (J2 (G5 (G5 t2 [[[2]]]) (G3 [[],[[1]]] [[[2]]])) 2)))
lemma Up (s p a:ℤ)(c:0<=s)(hp:0<=p)(b:0<=a):0<=((p+(a+2))+3)*((s+(p+(a+2))+2)*(a+2)+(s+(p+(a+2))+2)+(p+(a+2)))*((a+2)+2)*((p+(a+2))+2)*(2*(s+(p+(a+2))+2)-(p+(a+2))-1)*(2*(s+(p+(a+2))+2)-(p+(a+2))-2)*((s+(p+(a+2))+2)-(a+2))^2-((a+2)+1)*((s+(p+(a+2))+2)*(p+(a+2))+(s+(p+(a+2))+2)+2*(p+(a+2)))*(s+1)*((p+(a+2))+4)*s*((a+2)-1)*(2*(s+(p+(a+2))+2)-2 - (a+2))^2:=by
 have h:=Vr c hp b (p:=O8) (by decide);dsimp only[O8]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
def I2:P3:=(G3 [[[],[1]]] [[],[[1]]])
def Gv:P3:=(G3 I2 [[[],[1]]])
def Ge:P3:=(G3 (G3 [[[0,1]]] Gv) [[[2]]])
def Uq:P3:=(G2 (G2 (G2 (J2 (G3 Gv [[[3]]]) 2) (G3 (G3 (G2 Ge Gv) Ge) (G2 [[[2]]] Gv))) (G3 [[[0,1]]] [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) Gv) [[[2]]]))
def Ur:P3:=(G2 (G2 (G2 (G2 (G2 (G3 I2 [[[1]]]) (G3 [[[],[1]]] [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) I2)) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) [[[],[1]]])) (G5 Ge I2)) (G5 Ge [[[],[1]]]))
def Ht:P3:=(G2 (G2 (G2 (G2 (G2 (G3 (G3 (G2 Ge I2) Ge) Gv) (G3 I2 [[[2]]])) (G5 (G5 Ge [[[1]]]) I2)) (G3 Gv [[[2]]])) (G5 (G5 (G2 [[[2]]] Ge) Gv) [[[1]]])) (G2 (G2 (G2 (G2 (G2 (G3 Gv [[[3]]]) (G5 (G5 (G2 [[[2]]] Ge) Gv) [[[2]]])) (G3 [[[],[1]]] [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) [[[],[1]]])) (G5 Ge I2)) (G5 Ge [[[],[1]]])))
def Hu:P3:=(G2 (G2 (G2 (G2 (G2 (G3 (G3 (G2 Ge [[[],[1]]]) Ge) Gv) (G3 [[[],[1]]] [[[2]]])) (G5 (G5 Ge [[[1]]]) [[[],[1]]])) (G3 Gv [[[2]]])) (G5 (G5 (G2 [[[2]]] Ge) Gv) [[[1]]])) (G2 (G2 (G2 (G2 (G2 (G3 Gv [[[3]]]) (G5 (G5 (G2 [[[2]]] Ge) Gv) [[[2]]])) (G3 I2 [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) I2)) (G5 Ge I2)) (G5 Ge [[[],[1]]])))
def Hv:P3:=(G2 (G2 (G2 (G2 I2 (G5 (G5 (G2 [[[2]]] Ge) [[[1]]]) I2)) (G3 Gv [[[4]]])) [[[0,1]]]) (G2 (G2 (G2 (G2 (G2 (G2 (G3 (G3 (G2 Ge Gv) Ge) (G2 [[[2]]] Gv)) (G3 [[[0,1]]] [[[1]]])) (G3 I2 [[[1]]])) (G3 [[[],[1]]] [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) I2)) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) [[[],[1]]])) (G5 Ge [[[],[1]]])))
def Hw:P3:=(G2 (G2 (G2 (G2 [[[],[1]]] (G5 (G5 (G2 [[[2]]] Ge) [[[1]]]) [[[],[1]]])) (G3 Gv [[[4]]])) [[[0,1]]]) (G2 (G2 (G2 (G2 (G2 (G2 (G3 (G3 (G2 Ge Gv) Ge) (G2 [[[2]]] Gv)) (G3 [[[0,1]]] [[[1]]])) (G3 I2 [[[1]]])) (G3 [[[],[1]]] [[[1]]])) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) I2)) (G5 (G5 (G2 [[[2]]] Ge) [[[2]]]) [[[],[1]]])) (G5 Ge I2)))
def Vu:P3:=(G5 (G3 (G3 (G3 Ht Hu) Hv) Hw) (G2 (G2 [[[2]]] Uq) Ur))
lemma Oo (s p q:ℤ)(g:0<=s)(i:0<=q)(j:q<=p) (D m a b c d e f:ℤ) (k:D=p+q)(l:m=s+D+2) (n:a=(D+3)^2*(m*D+m+2*D)*(s+1)*(2*m-D-2)) (r:b=(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-p)*(m-q)) (t:c=(m*p+m+D)*(p+2)*(m-1-p)*(D+2)*(2*m-D-1)*((D+3)*(2*m-D-2)*(q+1)*(2*m-2-q)*(m-p)*(m-q))) (u:d=(m*q+m+D)*(q+2)*(m-1-q)*(D+2)*(2*m-D-1)*((D+3)*(2*m-D-2)*(p+1)*(2*m-2-p)*(m-p)*(m-q))) (v:e=p*(2*m-1-p)*(D+4)*s*((m*D+m+2*D)*(s+1)*(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-q))) (w:f=q*(2*m-1-q)*(D+4)*s*((m*D+m+2*D)*(s+1)*(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-p))) : 0<=c+d+e+f-2*a*b:=by
 have h:=Vr g i (show 0<=p-q by omega) (p:=Vu) (by decide);have x:e3 s q (p-q) I2=p:=by simp only[I2,J4,Va,Kb];ring
 have y:e3 s q (p-q) Gv=D:=by simp only[Gv,x,k,J4,Va]
 have z:e3 s q (p-q) Ge=m:=by simp only[Ge,y,l,J4,Ow,Rz]
 have eC:e3 s q (p-q) Uq=a:=by simp only[Uq,y,z,n,J4,Ow,O7,R3,It,Rz]
 have eP:e3 s q (p-q) Ur=b:=by simp only[Ur,x,z,r,J4,Ow,O7,It,Va]
 have e1:e3 s q (p-q) Ht=c:=by simp only[Ht,x,y,z,t,J4,Ow,O7,It,Va]
 have e2:e3 s q (p-q) Hu=d:=by simp only[Hu,x,y,z,u,J4,Ow,O7,It,Va]
 have h0:e3 s q (p-q) Hv=e:=by simp only[Hv,x,y,z,v,J4,Ow,O7,It,Rz,Va]
 have h5:e3 s q (p-q) Hw=f:=by simp only[Hw,x,y,z,w,J4,Ow,O7,It,Rz,Va]
 rw[Vu]at h;simp only[eC,eP,e1,e2,h0,h5,J4,Ow,O7,It]at h;exact h
lemma X5 (s p q:ℤ)(a:0<=s)(hp:0<=p)(b:0<=q)(_hDpos:0< p+q):
 let D:=p+q;let m:=s+D+2
 let Cden:=(D+3)^2*(m*D+m+2*D)*(s+1)*(2*m-D-2)
 let Pden:=(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-p)*(m-q)
 let T1p:=(m*p+m+D)*(p+2)*(m-1-p)*(D+2)*(2*m-D-1)*((D+3)*(2*m-D-2)*(q+1)*(2*m-2-q)*(m-p)*(m-q))
 let T1q:=(m*q+m+D)*(q+2)*(m-1-q)*(D+2)*(2*m-D-1)*((D+3)*(2*m-D-2)*(p+1)*(2*m-2-p)*(m-p)*(m-q))
 let T2p:=p*(2*m-1-p)*(D+4)*s*((m*D+m+2*D)*(s+1)*(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-q))
 let T2q:=q*(2*m-1-q)*(D+4)*s*((m*D+m+2*D)*(s+1)*(p+1)*(q+1)*(2*m-2-p)*(2*m-2-q)*(m-p))
 0<=T1p+T1q+T2p+T2q-2*Cden*Pden:=by
 intro D m Cden Pden T1p T1q T2p T2q
 by_cases hqp:q<=p
 . exact Oo s p q a b hqp D m Cden Pden T1p T1q T2p T2q rfl rfl rfl rfl rfl rfl rfl rfl
 . have h:=Oo s q p a hp (by omega) D m Cden Pden T1q T1p T2q T2p
    (by dsimp only[D];ring) rfl rfl (by dsimp only[Pden];ring) (by dsimp only[T1q];ring) (by dsimp only[T1p];ring) (by dsimp only[T2q];ring) (by dsimp only[T2p];ring)
   linarith
lemma O2 (m d:ℕ)(a:d<=m) : m.descFactorial d*(m-d).factorial=m.factorial:=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rw[Nat.descFactorial_succ];have b:(m-d)*(m-(d+1)).factorial=(m-d).factorial:=by
   have h:=Nat.mul_factorial_pred (show m-d ≠ 0 by omega);rwa[show m-d - 1=m-(d+1) by omega]at h
  calc (m-d)*m.descFactorial d*(m-(d+1)).factorial
        =m.descFactorial d*((m-d)*(m-(d+1)).factorial):=by ring
   _=m.descFactorial d*(m-d).factorial:=by rw[b]
   _=m.factorial:=ih (by omega)
lemma Gz (n k a r s:ℕ) (f:a+3<=n) (b:r<=n-a - 3) (c:r<=k+1) (d:s<=n+k) (e:n+k-s<=n-a - 3+r) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*F (n-a) r= ((n+k-s).factorial:ℤ)*((n-a - 2-r:ℕ):ℤ)* (((n-a - 3+r).descFactorial (n-a - 3+r-(n+k-s)):ℕ):ℤ)* (((k+1).descFactorial (k+1-r):ℕ):ℤ)* (((n-2).descFactorial a:ℕ):ℤ):=by
 have w:=J7 (v:=n-a) (k:=r) (by omega) b;have y:(n-a - 3+r).choose r*r.factorial*(n-a - 3).factorial=(n-a - 3+r).factorial:=by
  have h:=Nat.choose_mul_factorial_mul_factorial (show r<=n-a - 3+r by omega);have g:n-a - 3+r-r=n-a - 3:=(by omega);rw[g]at h;exact h
 have u:(n-a - 2)*(n-a - 3).factorial=(n-a - 2).factorial:=by
  have h:=Nat.mul_factorial_pred (show n-a - 2 ≠ 0 by omega);have g:n-a - 2-1=n-a - 3:=(by omega);rw[g]at h;exact h
 have p:(k+1).descFactorial (k+1-r)*r.factorial=(k+1).factorial:=by
  have h:=O2 (k+1) (k+1-r) (by omega);have g:k+1-(k+1-r)=r:=(by omega);rw[g]at h;exact h
 have q:(n-2).descFactorial a*(n-a - 2).factorial=(n-2).factorial:=by
  have h:=O2 (n-2) a (by omega);have g:n-2 - a=n-a - 2:=(by omega);rw[g]at h;exact h
 have j:(n-a - 3+r).descFactorial (n-a - 3+r-(n+k-s))*(n+k-s).factorial=(n-a - 3+r).factorial:=by
  have h:=O2 (n-a - 3+r) (n-a - 3+r-(n+k-s)) (by omega);have g:n-a - 3+r-(n-a - 3+r-(n+k-s))=n+k-s:=(by omega);rw[g]at h;exact h
 have x:(((n-a - 3+r).choose r:ℕ):ℤ)*(r.factorial:ℤ)*((n-a - 3).factorial:ℤ)=((n-a - 3+r).factorial:ℤ):=(by exact_mod_cast y);have t:((n-a - 2:ℕ):ℤ)*((n-a - 3).factorial:ℤ)=((n-a - 2).factorial:ℤ):=(by exact_mod_cast u);have l:(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(r.factorial:ℤ)=((k+1).factorial:ℤ):=(by exact_mod_cast p);have m:(((n-2).descFactorial a:ℕ):ℤ)*((n-a - 2).factorial:ℤ)=((n-2).factorial:ℤ):=(by exact_mod_cast q);have i:(((n-a - 3+r).descFactorial (n-a - 3+r-(n+k-s)):ℕ):ℤ)*((n+k-s).factorial:ℤ)=((n-a - 3+r).factorial:ℤ):=by exact_mod_cast j
 calc ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*F (n-a) r
       =(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(((n-2).descFactorial a:ℕ):ℤ)*((r.factorial:ℤ)*((n-a - 3).factorial:ℤ)*(((n-a - 2:ℕ):ℤ)*F (n-a) r)):=by
        rw[<- l,<- m,<- t];ring
  _=(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(((n-2).descFactorial a:ℕ):ℤ)*((r.factorial:ℤ)*((n-a - 3).factorial:ℤ)*(((n-a - 2-r:ℕ):ℤ)*(((n-a - 3+r).choose r:ℕ):ℤ))):=by rw[w]
  _=(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(((n-2).descFactorial a:ℕ):ℤ)*((n-a - 2-r:ℕ):ℤ)*((((n-a - 3+r).choose r:ℕ):ℤ)*(r.factorial:ℤ)*((n-a - 3).factorial:ℤ)):=by ring
  _=(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(((n-2).descFactorial a:ℕ):ℤ)*((n-a - 2-r:ℕ):ℤ)*((n-a - 3+r).factorial:ℤ):=by rw[x]
  _=(((k+1).descFactorial (k+1-r):ℕ):ℤ)*(((n-2).descFactorial a:ℕ):ℤ)*((n-a - 2-r:ℕ):ℤ)*((((n-a - 3+r).descFactorial (n-a - 3+r-(n+k-s)):ℕ):ℤ)*((n+k-s).factorial:ℤ)):=by rw[<- i]
  _=_:=by ring
lemma Ip (m:ℕ):((m.descFactorial 0:ℕ):ℤ)=1:=by simp
lemma Ij (m:ℕ):((m.descFactorial 1:ℕ):ℤ)=(m:ℤ):=by simp
lemma R5 (m:ℕ)(a:1<=m):((m.descFactorial 2:ℕ):ℤ)=(m:ℤ)*((m:ℤ)-1):=by
 simp[Nat.descFactorial_succ];zify [a];ring
lemma X6 (m:ℕ)(a:2<=m) : ((m.descFactorial 3:ℕ):ℤ)=(m:ℤ)*((m:ℤ)-1)*((m:ℤ)-2):=by
 simp[Nat.descFactorial_succ];zify [show 1<=m by omega,a];ring
lemma R6 (m:ℕ)(a:3<=m) : ((m.descFactorial 4:ℕ):ℤ)=(m:ℤ)*((m:ℤ)-1)*((m:ℤ)-2)*((m:ℤ)-3):=by
 simp[Nat.descFactorial_succ];zify [show 1<=m by omega,show 2<=m by omega,a];ring
lemma R7 (m:ℕ)(a:4<=m) : ((m.descFactorial 5:ℕ):ℤ)= (m:ℤ)*((m:ℤ)-1)*((m:ℤ)-2)*((m:ℤ)-3)*((m:ℤ)-4):=by
 simp[Nat.descFactorial_succ]
 zify [show 1<=m by omega,show 2<=m by omega,show 3<=m by omega,a];ring
lemma Ai (m:ℕ)(a:5<=m) : ((m.descFactorial 6:ℕ):ℤ)= (m:ℤ)*((m:ℤ)-1)*((m:ℤ)-2)*((m:ℤ)-3)*((m:ℤ)-4)*((m:ℤ)-5):=by
 simp[Nat.descFactorial_succ]
 zify [show 1<=m by omega,show 2<=m by omega,show 3<=m by omega,show 4<=m by omega,a];ring
lemma Je {v:ℕ}(a:4<=v):F v 1=(v:ℤ)-3:=by
 have h:=J7 (v:=v) (k:=1) (by omega) (by omega);have b:(v-3+1).choose 1=v-2:=by rw[Nat.choose_one_right];omega
 rw[b]at h;have d:(0:ℤ)<((v-2:ℕ):ℤ):=(by omega);have c:F v 1=((v-2 - 1:ℕ):ℤ):=(by nlinarith);rw[c];omega
lemma Ik {v:ℕ}(a:5<=v):2*F v 2=((v:ℤ)-4)*((v:ℤ)-1):=by
 have h:=I1 (v-3) 1 (by omega);have c:v-3+3=v:=(by omega);have d:v-3+1-1=v-3:=(by omega);have e:v-3 - 1=v-4:=(by omega);have f:v-3+1+1=v-1:=(by omega);rw[c,d,e,f,Je (by omega)]at h;have b:(0:ℤ)<(v:ℤ)-3:=by omega
 zify [show 3<=v by omega,show 4<=v by omega,show 1<=v by omega]at h
 nlinarith
lemma Jf {v:ℕ}(a:6<=v) : 6*F v 3=((v:ℤ)-5)*((v:ℤ)-1)*(v:ℤ):=by
 have h:=I1 (v-3) 2 (by omega);have f:v-3+1-2=v-4:=(by omega);have g:v-3 - 2=v-5:=(by omega);have i:v-3+2+1=v:=(by omega);rw[i,f,g]at h;have e:=Ik (v:=v) (by omega);have c:((v-4:ℕ):ℤ)=(v:ℤ)-4:=(by omega);have b:((v-5:ℕ):ℤ)=(v:ℤ)-5:=(by omega);rw[c,b]at h;have d:((v:ℤ)-4)*(6*F v 3)=((v:ℤ)-4)*(((v:ℤ)-5)*((v:ℤ)-1)*(v:ℤ)):=by
  calc ((v:ℤ)-4)*(6*F v 3)=2*(((v:ℤ)-4)*((2+1:ℕ):ℤ)*F v (2+1)):=by norm_num;ring
   _=2*(((v:ℤ)-5)*(v:ℤ)*F v 2):=by rw[h]
   _=((v:ℤ)-5)*(v:ℤ)*(2*F v 2):=by ring
   _=((v:ℤ)-5)*(v:ℤ)*(((v:ℤ)-4)*((v:ℤ)-1)):=by rw[e]
   _=_:=by ring
 exact mul_left_cancel₀ (by omega) d
lemma Kd {v:ℕ}(a:7<=v) : 24*F v 4=((v:ℤ)-6)*((v:ℤ)-1)*(v:ℤ)*((v:ℤ)+1):=by
 have h:=I1 (v-3) 3 (by omega);have f:v-3+3=v:=(by omega);have g:v-3+1-3=v-5:=(by omega);have i:v-3 - 3=v-6:=(by omega);have j:v-3+3+1=v+1:=(by omega);rw[j,f,g,i]at h;have e:=Jf (v:=v) (by omega);have c:((v-5:ℕ):ℤ)=(v:ℤ)-5:=(by omega);have b:((v-6:ℕ):ℤ)=(v:ℤ)-6:=(by omega);rw[c,b]at h;have d:((v:ℤ)-5)*(24*F v 4)=((v:ℤ)-5)*(((v:ℤ)-6)*((v:ℤ)-1)*(v:ℤ)*((v:ℤ)+1)):=by
  calc ((v:ℤ)-5)*(24*F v 4)=6*(((v:ℤ)-5)*((3+1:ℕ):ℤ)*F v (3+1)):=by norm_num;ring
   _=6*(((v:ℤ)-6)*((v+1:ℕ):ℤ)*F v 3):=by rw[h]
   _=((v:ℤ)-6)*((v:ℤ)+1)*(6*F v 3):=by push_cast;ring
   _=((v:ℤ)-6)*((v:ℤ)+1)*(((v:ℤ)-5)*((v:ℤ)-1)*(v:ℤ)):=by rw[e]
   _=_:=by ring
 exact mul_left_cancel₀ (by omega) d
lemma Bx {v:ℕ}(a:8<=v) : 120*F v 5=((v:ℤ)-7)*((v:ℤ)-1)*(v:ℤ)*((v:ℤ)+1)*((v:ℤ)+2):=by
 have h:=I1 (v-3) 4 (by omega);have f:v-3+3=v:=(by omega);have g:v-3+1-4=v-6:=(by omega);have i:v-3 - 4=v-7:=(by omega);have j:v-3+4+1=v+2:=(by omega);rw[j,f,g,i]at h;have e:=Kd (v:=v) (by omega);have c:((v-6:ℕ):ℤ)=(v:ℤ)-6:=(by omega);have b:((v-7:ℕ):ℤ)=(v:ℤ)-7:=(by omega);rw[c,b]at h;have d:((v:ℤ)-6)*(120*F v 5)=((v:ℤ)-6)*(((v:ℤ)-7)*((v:ℤ)-1)*(v:ℤ)*((v:ℤ)+1)*((v:ℤ)+2)):=by
  calc ((v:ℤ)-6)*(120*F v 5)=24*(((v:ℤ)-6)*((4+1:ℕ):ℤ)*F v (4+1)):=by norm_num;ring
   _=24*(((v:ℤ)-7)*((v+2:ℕ):ℤ)*F v 4):=by rw[h]
   _=((v:ℤ)-7)*((v:ℤ)+2)*(24*F v 4):=by push_cast;ring
   _=((v:ℤ)-7)*((v:ℤ)+2)*(((v:ℤ)-6)*((v:ℤ)-1)*(v:ℤ)*((v:ℤ)+1)):=by rw[e]
   _=_:=by ring
 exact mul_left_cancel₀ (by omega) d
lemma Bq {v a:ℕ}(b:3<=v)(c:a+1<=v-3):F v a<=F v (a+1):=by
 have h:=I1 (v-3) a (by omega);have f:v-3+3=v:=(by omega);rw[f]at h;have e:(0:ℤ)<((v-3+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ):=by
  have:0< v-3+1-a:=by omega
  positivity
 have d:((v-3+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)<=((v-3 - a:ℕ):ℤ)*((v-3+a+1:ℕ):ℤ):=by
  have i:1<=v-3 - a:=by omega
  zify [show a<=v-3+1 by omega,show a<=v-3 by omega]
  nlinarith
 have g:0<=F v a:=Gd _ _;nlinarith
lemma Go {n k:ℕ}(a:6<=n)(b:k<=n-2):0<=M n k:=by
 unfold M shift
 by_cases hk0:k=0
 . subst hk0;simp[I3]
 . by_cases hk1:k=1
   . subst hk1;simp[I3,Je (v:=n-1) (by omega)];omega
   . have t:1<=k:=(by omega);have u:2<=k:=(by omega);simp only[t,u,↓reduceIte]
     by_cases htop:k=n-2
     . subst htop;have e:n-2 - 1=n-3:=(by omega);have f:n-2 - 2=n-1 - 3:=(by omega);rw[e,f,Jd (v:=n) (by omega),G4 (by omega) (by omega),G4 (by omega) (by omega),Jd (v:=n-1) (by omega),show n-1 - 3=n-4 by omega];have w:=V8 (n-4);have g:n-4+1=n-3:=(by omega);have h:n-4+2=n-2:=(by omega);have i:2*(n-4)+1=2*n-7:=(by omega);rw[g,h,i]at w;have q:(0:ℤ)<((n-2:ℕ):ℤ):=(by omega);have x:0<=C (n-4):=Ie _;have r:2*((n-2:ℕ):ℤ)<=2*((2*n-7:ℕ):ℤ):=(by omega);nlinarith
     ·
      have c:=O3 (v:=n) (by omega) (k-1);have j:k-1 ≠ n-2:=(by omega);rw[if_neg j,sub_zero]at c;have l:shift (F n) 1 (k-1)=F n (k-2):=by
       unfold shift
       have:1<=k-1:=by omega
       have m:k-1 - 1=k-2:=(by omega);simp[this,m]
      rw[l]at c;have d:F (n-1) (k-2)<=F (n-1) (k-1):=by
       by_cases hlt:k-1<=n-4
       . have m:k-2+1=k-1:=(by omega);rw[<- m];exact Bq (by omega) (by omega)
       . have p:k=n-3:=(by omega);subst p;have e1:n-3 - 2=n-1 - 4:=(by omega);have e2:n-3 - 1=n-1 - 3:=(by omega);rw[e1,e2,Jd (v:=n-1) (by omega),O1 (v:=n-1) (by omega)]
      have y:0<=F (n-1) k:=Gd _ _;have s:0<=F n (k-2):=Gd _ _;linarith
lemma Hx {n j k:ℕ}(b:4<=n)(c:2<=j)(a:j+2<=n)(d:n-1<=k) : N n j k=0:=by
 unfold N shift;have f:1<=k:=(by omega);have g:2<=k:=(by omega);simp only[f,g,↓reduceIte];rw[G4 (by omega) (by omega:n-3< k-1),G4 (by omega) (by omega:n-1 - 3< k),G4 (by omega) (by omega:n-1 - 3< k-1),G4 (by omega) (by omega:n-1 - 3< k-2)];have e:∀ r,n-3<=r->P n j r=0:=by
  intro r hr;unfold P;apply sum_eq_zero;intro i hi;rw[mem_range]at hi
  by_cases hj3:j<=2
  . by_cases hi0:i=0
    . subst hi0
      by_cases hnj:n-j<=2
      . rw[I4 hnj,if_neg (by omega),mul_zero]
      . rw[G4 (by omega) (by omega:n-j - 3< r-0),mul_zero]
    . rw[I4 hj3,if_neg hi0,zero_mul]
  . by_cases hnj:n-j<=2
    . by_cases hi0:r-i=0
      . rw[G4 (by omega) (by omega:j-3< i),zero_mul]
      . rw[I4 hnj,if_neg hi0,mul_zero]
    . by_cases hi1:j-3< i
      . rw[G4 (by omega) hi1,zero_mul]
      . rw[G4 (by omega) (by omega:n-j - 3< r-i),mul_zero]
 rw[e (k-1) (by omega),e (k-2) (by omega)];ring
lemma O9 {n k:ℕ}(a:6<=n)(b:k<=n-3) : N n 2 k=F n k-shift (F (n-1)) 3 k:=by
 unfold N;have m:∀ r,P n 2 r=F (n-2) r:=fun r=> R2 (by omega) r;have f:shift (P n 2) 1 k=shift (F (n-2)) 1 k:=by unfold shift;split_ifs<;> simp[m]
 have g:shift (P n 2) 2 k=shift (F (n-2)) 2 k:=by unfold shift;split_ifs<;> simp[m]
 rw[f,g];have i:=O3 (v:=n) (by omega) k;have p:k ≠ n-2:=(by omega);rw[if_neg p,sub_zero]at i;have d:∀ r ≤ n-4,F (n-1) r-shift (F (n-1)) 1 r=F (n-2) r:=by
  intro r hr;have h:=O3 (v:=n-1) (by omega) r;have q:r ≠ n-1 - 2:=(by omega);have s:n-1 - 1=n-2:=(by omega);rw[if_neg q,sub_zero,s]at h;exact h
 have j:shift (F (n-2)) 1 k=shift (F (n-1)) 1 k-shift (F (n-1)) 2 k:=by
  unfold shift
  by_cases hk1:1<=k
  . have u:=d (k-1) (by omega);simp only[hk1,↓reduceIte];rw[<- u];unfold shift
    by_cases c:2<=k
    . have h1':1<=k-1:=(by omega);have t:k-1 - 1=k-2:=(by omega);simp[c,h1',t]
    . have h1':¬ 1<=k-1:=(by omega);simp[c,h1']
  . have c:¬ 2<=k:=(by omega);simp[hk1,c]
 have l:shift (F (n-2)) 2 k=shift (F (n-1)) 2 k-shift (F (n-1)) 3 k:=by
  unfold shift
  by_cases c:2<=k
  . have w:=d (k-2) (by omega);simp only[c,↓reduceIte];rw[<- w];unfold shift
    by_cases e:3<=k
    . have h1':1<=k-2:=(by omega);have t:k-2 - 1=k-3:=(by omega);simp[e,h1',t]
    . have h1':¬ 1<=k-2:=(by omega);simp[e,h1']
  . have e:¬ 3<=k:=(by omega);simp[c,e]
 rw[j,l];linarith
lemma B7 {n:ℕ}(a:6<=n) : N n 2 (n-2)=F n (n-3)-2*F (n-1) (n-4):=by
 unfold N shift;have b:1<=n-2:=(by omega);have c:2<=n-2:=(by omega);simp only[b,c,↓reduceIte];have e1:n-2 - 1=n-3:=(by omega);have e2:n-2 - 2=n-4:=(by omega);rw[e1,e2,R2 (by omega),R2 (by omega),G4 (by omega) (by omega:n-1 - 3< n-2),G4 (by omega) (by omega:n-1 - 3< n-3),G4 (by omega) (by omega:n-2 - 3< n-3),G4 (by omega) (by omega:n-2 - 3< n-4)];ring
theorem Bm {n k:ℕ}(e:18<=n)(c:1<=k)(d:k<=n-3) : N n 2 (k-1)*N n 2 (k+1)<=N n 2 k^2:=by
 by_cases hsmall:k<=3
 ·
  rw[O9 (by omega) (by omega),O9 (by omega) (by omega),O9 (by omega) (by omega)];have hx:(0:ℤ)<=(n:ℤ)-18:=(by omega);set x:ℤ:=(n:ℤ)-18;have i:(n:ℤ)=x+18:=(by omega);have h5:((n-1:ℕ):ℤ)=x+17:=(by omega);have hq:(0:ℤ)<120*120:=(by norm_num);interval_cases k
  ·
   simp only[shift,show ¬ (3:ℕ)<=0 by omega,show ¬ (3:ℕ)<=1 by omega,show ¬ (3:ℕ)<=2 by omega,↓reduceIte,sub_zero,show 1-1=0 by rfl,show 1+1=2 by rfl,I3,Je (v:=n) (by omega)];have h2:=Ik (v:=n) (by omega);nlinarith
  ·
   simp only[shift,show ¬ (3:ℕ)<=1 by omega,show ¬ (3:ℕ)<=2 by omega,show (3:ℕ)<=3 by omega,↓reduceIte,sub_zero,Nat.sub_self,I3,Je (v:=n) (by omega)];have h2:=Ik (v:=n) (by omega);have h3:=Jf (v:=n) (by omega);have hr:6*(F n 2)^2-6*(((n:ℤ)-3)*(F n 3-1))>=0:=by
    have:12*(F n 2^2-((n:ℤ)-3)*(F n 3-1))=3*((2*F n 2)^2)-2*((n:ℤ)-3)*(6*F n 3-6):=by ring
    rw[h2,h3,i]at this;have hd:0<=3*(((x+18)-4)*((x+18)-1))^2 -
     2*((x+18)-3)*(((x+18)-5)*((x+18)-1)*(x+18)-6):=by
     have he:3*(((x+18)-4)*((x+18)-1))^2 -
      2*((x+18)-3)*(((x+18)-5)*((x+18)-1)*(x+18)-6)=
      50772+x*(13494+x*(1349+x*(60+x))):=by ring
     rw[he];positivity
    linarith
   linarith
  ·
   simp only[shift,show ¬ (3:ℕ)<=2 by omega,show (3:ℕ)<=3 by omega,show (3:ℕ)<=4 by omega,↓reduceIte,sub_zero,Nat.sub_self,show 4-3=1 by omega,show 3-1=2 by rfl,show 3+1=4 by rfl,I3,Je (v:=n-1) (by omega)];have h2:=Ik (v:=n) (by omega);have h3:=Jf (v:=n) (by omega);have h4:=Kd (v:=n) (by omega);have hf:144*((F n 3-1)^2-F n 2*(F n 4-(((n-1:ℕ):ℤ)-3)))=4*(6*F n 3-6)^2-3*(2*F n 2)*(24*F n 4-24*(((n-1:ℕ):ℤ)-3)):=by
    ring
   rw[h2,h3,h4,i,h5]at hf;have hd:0<=4*(((x+18)-5)*((x+18)-1)*(x+18)-6)^2 -
    3*(((x+18)-4)*((x+18)-1))*(((x+18)-6)*((x+18)-1)*(x+18)*((x+18)+1)-24*(x+17-3)):=by
    have he:4*(((x+18)-5)*((x+18)-1)*(x+18)-6)^2 -
     3*(((x+18)-4)*((x+18)-1))*(((x+18)-6)*((x+18)-1)*(x+18)*((x+18)+1)-24*(x+17-3))=
     13532688+x*(5270772+x*(855364+x*(73983+x*(3595+x*(93+x))))):=by
     ring
    rw[he];positivity
   rw[h5];linarith
 ·
  push Not at hsmall
  by_cases htop:k=n-3
  ·
   subst htop;rw[show n-3+1=n-2 by omega,B7 (by omega),O9 (by omega) (by omega),O9 (by omega) (by omega)];simp only[shift,show 3<=n-3 - 1 by omega,show 3<=n-3 by omega,↓reduceIte];set f:ℤ:=((n-3+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+(n-3)-8).factorial:ℤ);have q:0< f:=(by positivity);have hk:0< g:=(by positivity);set x:ℤ:=(n:ℤ)-18;have hx:0<=x:=(by omega);have i:(n:ℤ)=x+18:=(by omega);have u:=Gz n (n-3) 0 (n-3 - 1) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have w:=Gz n (n-3) 1 (n-3 - 1-3) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have z:=Gz n (n-3) 0 (n-3) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have h0:=Gz n (n-3) 1 (n-3 - 3) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have hg:=Gz n (n-3) 1 (n-4) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have l:∀ (t:ℤ),0<=f^2*t->0<=t:=fun t ht=> nonneg_of_mul_nonneg_right ht (sq_pos_of_pos q)
   suffices h:0<=(F n (n-3)-F (n-1) (n-3 - 3))^2 -
    (F n (n-3 - 1)-F (n-1) (n-3 - 1-3))*(F n (n-3)-2*F (n-1) (n-4)) by
    linarith
   apply l
   have h1:f^2*((F n (n-3)-F (n-1) (n-3 - 3))^2 -
    (F n (n-3 - 1)-F (n-1) (n-3 - 1-3))*(F n (n-3)-2*F (n-1) (n-4)))=
    (f*F n (n-3)-f*F (n-1) (n-3 - 3))^2 -
    (f*F n (n-3 - 1)-f*F (n-1) (n-3 - 1-3))*(f*F n (n-3)-2*(f*F (n-1) (n-4))):=by ring
   rw[h1];have h6:f*F n (n-3 - 1)=g*(((x+18)-((x+18)-3)-1)*((x+18)+((x+18)-3)-7)*((x+18)+((x+18)-3)-6)*((x+18)+((x+18)-3)-5)*((x+18)+((x+18)-3)-4)*(((x+18)-3)+1)*((x+18)-3)):=by
    have h:=u;rw[show n-0=n by omega]at h;rw[show n-3+(n-3 - 1)-(n+(n-3)-8)=4 by omega,show n-3+1-(n-3 - 1)=2 by omega,R6 _ (by omega),R5 _ (by omega),Ip]at h;have m:((n-2 - (n-3 - 1):ℕ):ℤ)=2:=(by omega);have p:((n-3+(n-3 - 1):ℕ):ℤ)=2*(n:ℤ)-7:=(by omega);have s:((n-3+1:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s,i];ring
   have h7:f*F (n-1) (n-3 - 1-3)=g*(((x+18)-((x+18)-3) - -1)*(((x+18)-3)+1)*((x+18)-3)*(((x+18)-3)-1)*(((x+18)-3)-2)*(((x+18)-3)-3)*((x+18)-2)):=by
    have h:=w;rw[show n-1 - 3+(n-3 - 1-3)-(n+(n-3)-8)=0 by omega,show n-3+1-(n-3 - 1-3)=5 by omega,Ip,R7 _ (by omega),Ij]at h;have m:((n-1 - 2-(n-3 - 1-3):ℕ):ℤ)=4:=(by omega);have p:((n-3+1:ℕ):ℤ)=(n:ℤ)-2:=(by omega);have s:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s,i];ring
   have h8:f*F n (n-3)=g*(((x+18)-((x+18)-3)-2)*((x+18)+((x+18)-3)-7)*((x+18)+((x+18)-3)-6)*((x+18)+((x+18)-3)-5)*((x+18)+((x+18)-3)-4)*((x+18)+((x+18)-3)-3)*(((x+18)-3)+1)):=by
    have h:=z;rw[show n-0=n by omega]at h;rw[show n-3+(n-3)-(n+(n-3)-8)=5 by omega,show n-3+1-(n-3)=1 by omega,R7 _ (by omega),Ij,Ip]at h;have m:((n-2 - (n-3):ℕ):ℤ)=1:=(by omega);have p:((n-3+(n-3):ℕ):ℤ)=2*(n:ℤ)-6:=(by omega);have s:((n-3+1:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s,i];ring
   have h9:f*F (n-1) (n-3 - 3)=g*(((x+18)-((x+18)-3)-0)*((x+18)+((x+18)-3)-7)*(((x+18)-3)+1)*((x+18)-3)*(((x+18)-3)-1)*(((x+18)-3)-2)*((x+18)-2)):=by
    have h:=h0;rw[show n-1 - 3+(n-3 - 3)-(n+(n-3)-8)=1 by omega,show n-3+1-(n-3 - 3)=4 by omega,Ij,R6 _ (by omega),Ij]at h;have m:((n-1 - 2-(n-3 - 3):ℕ):ℤ)=3:=(by omega);have p:((n-1 - 3+(n-3 - 3):ℕ):ℤ)=2*(n:ℤ)-10:=(by omega);have s:((n-3+1:ℕ):ℤ)=(n:ℤ)-2:=(by omega);have c4:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s,c4,i];ring
   have hl:f*F (n-1) (n-4)=g*(((x+18)-((x+18)-3)-2)*((x+18)+((x+18)-3)-7)*((x+18)+((x+18)-3)-6)*((x+18)+((x+18)-3)-5)*(((x+18)-3)+1)*((x+18)-3)*((x+18)-2)):=by
    have h:=hg;rw[show n-1 - 3+(n-4)-(n+(n-3)-8)=3 by omega,show n-3+1-(n-4)=2 by omega,X6 _ (by omega),R5 _ (by omega),Ij]at h;have m:((n-1 - 2-(n-4):ℕ):ℤ)=1:=(by omega);have p:((n-1 - 3+(n-4):ℕ):ℤ)=2*(n:ℤ)-8:=(by omega);have s:((n-3+1:ℕ):ℤ)=(n:ℤ)-2:=(by omega);have c4:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s,c4,i];ring
   rw[h6,h7,h8,h9,hl];have r:=Xs x hx
   have hh:(g*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1)) -
    g*((x+18-(x+18-3)-0)*(x+18+(x+18-3)-7)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-2)))^2 -
    (g*((x+18-(x+18-3)-1)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18-3+1)*(x+18-3)) -
     g*((x+18-(x+18-3) - -1)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-3 - 3)*(x+18-2)))*
    (g*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1)) -
     2*(g*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2))))=
    g^2*(((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1) -
     (x+18-(x+18-3)-0)*(x+18+(x+18-3)-7)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-2))^2 -
    ((x+18-(x+18-3)-1)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18-3+1)*(x+18-3) -
     (x+18-(x+18-3) - -1)*(x+18-3+1)*(x+18-3)*(x+18-3 - 1)*(x+18-3 - 2)*(x+18-3 - 3)*(x+18-2))*
    ((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18+(x+18-3)-4)*(x+18+(x+18-3)-3)*(x+18-3+1) -
     2*((x+18-(x+18-3)-2)*(x+18+(x+18-3)-7)*(x+18+(x+18-3)-6)*(x+18+(x+18-3)-5)*(x+18-3+1)*(x+18-3)*(x+18-2)))):=by ring
   rw[hh];exact mul_nonneg (sq_nonneg _) r
  ·
   rw[O9 (by omega) (by omega),O9 (by omega) (by omega),O9 (by omega) (by omega)];simp only[shift,show 3<=k-1 by omega,show 3<=k by omega,show 3<=k+1 by omega,↓reduceIte];set f:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+k-8).factorial:ℤ);have q:0< f:=(by positivity);set a:ℤ:=(k:ℤ)-4;set b:ℤ:=(n:ℤ)-4 - (k:ℤ);have ha:0<=a:=(by omega);have hb:0<=b:=(by omega);have j:(k:ℤ)=a+4:=(by omega);have i:(n:ℤ)=a+b+8:=(by omega);have u:=Gz n k 0 (k-1) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have w:=Gz n k 1 (k-1 - 3) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have z:=Gz n k 0 k 8 (by omega) (by omega) (by omega) (by omega) (by omega);have h0:=Gz n k 1 (k-3) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have hi:=Gz n k 0 (k+1) 8 (by omega) (by omega) (by omega) (by omega) (by omega);have hj:=Gz n k 1 (k+1-3) 8 (by omega) (by omega) (by omega) (by omega) (by omega)
   suffices h:0<=(F n k-F (n-1) (k-3))^2 -
    (F n (k-1)-F (n-1) (k-1 - 3))*(F n (k+1)-F (n-1) (k+1-3)) by linarith
   apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos q)
   have h1:f^2*((F n k-F (n-1) (k-3))^2 -
    (F n (k-1)-F (n-1) (k-1 - 3))*(F n (k+1)-F (n-1) (k+1-3)))=
    (f*F n k-f*F (n-1) (k-3))^2 -
    (f*F n (k-1)-f*F (n-1) (k-1 - 3))*(f*F n (k+1)-f*F (n-1) (k+1-3)):=by ring
   rw[h1];have hm:∀ (x y:ℤ),x=y->x=y:=fun _ _ h=> h;have h6:f*F n (k-1)=g*((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+4+1)*(a+4)):=by
    have h:=u;rw[show n-0=n by omega]at h;rw[show n-3+(k-1)-(n+k-8)=4 by omega,show k+1-(k-1)=2 by omega,R6 _ (by omega),R5 _ (by omega),Ip]at h;rw[h];zify [show 1<=k by omega,show 2<=n by omega,show 3<=n by omega,show k-1<=n-2 by omega];rw[j,i];ring
   have h7:f*F (n-1) (k-1 - 3)=g*((a+b+8-(a+4) - -1)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+4-3)*(a+b+8-2)):=by
    have h:=w;rw[show n-1 - 3+(k-1 - 3)-(n+k-8)=0 by omega,show k+1-(k-1 - 3)=5 by omega,Ip,R7 _ (by omega),Ij]at h;have m:((n-1 - 2-(k-1 - 3):ℕ):ℤ)=(n:ℤ)-(k:ℤ)+1:=(by omega);have p:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p];push_cast;rw[j,i];ring
   have h8:f*F n k=g*((a+b+8-(a+4)-2)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+4+1)):=by
    have h:=z;rw[show n-0=n by omega]at h;rw[show n-3+k-(n+k-8)=5 by omega,show k+1-k=1 by omega,R7 _ (by omega),Ij,Ip]at h;have m:((n-2 - k:ℕ):ℤ)=(n:ℤ)-2 - (k:ℤ):=(by omega);have p:((n-3+k:ℕ):ℤ)=(n:ℤ)-3+(k:ℤ):=(by omega);rw[h,m,p];push_cast;rw[j,i];ring
   have h9:f*F (n-1) (k-3)=g*((a+b+8-(a+4)-0)*(a+b+8+(a+4)-7)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+b+8-2)):=by
    have h:=h0;rw[show n-1 - 3+(k-3)-(n+k-8)=1 by omega,show k+1-(k-3)=4 by omega,Ij,R6 _ (by omega),Ij]at h;have m:((n-1 - 2-(k-3):ℕ):ℤ)=(n:ℤ)-(k:ℤ):=(by omega);have p:((n-1 - 3+(k-3):ℕ):ℤ)=(n:ℤ)+(k:ℤ)-7:=(by omega);have s:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s];push_cast;rw[j,i];ring
   have ho:f*F n (k+1)=g*((a+b+8-(a+4)-3)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+b+8+(a+4)-2)):=by
    have h:=hi;rw[show n-0=n by omega]at h;rw[show n-3+(k+1)-(n+k-8)=6 by omega,show k+1-(k+1)=0 by omega,Ai _ (by omega),Ip,Ip]at h;have m:((n-2 - (k+1):ℕ):ℤ)=(n:ℤ)-(k:ℤ)-3:=(by omega);have p:((n-3+(k+1):ℕ):ℤ)=(n:ℤ)+(k:ℤ)-2:=(by omega);rw[h,m,p];rw[j,i];ring
   have hp:f*F (n-1) (k+1-3)=g*((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+4+1)*(a+4)*(a+4-1)*(a+b+8-2)):=by
    have h:=hj;rw[show n-1 - 3+(k+1-3)-(n+k-8)=2 by omega,show k+1-(k+1-3)=3 by omega,R5 _ (by omega),X6 _ (by omega),Ij]at h;have m:((n-1 - 2-(k+1-3):ℕ):ℤ)=(n:ℤ)-(k:ℤ)-1:=(by omega);have p:((n-1 - 3+(k+1-3):ℕ):ℤ)=(n:ℤ)+(k:ℤ)-6:=(by omega);have s:((n-2:ℕ):ℤ)=(n:ℤ)-2:=(by omega);rw[h,m,p,s];push_cast;rw[j,i];ring
   rw[h6,h7,h8,h9,ho,hp];have r:=Xr a b ha hb
   have hc:(g*((a+b+8-(a+4)-2)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+4+1)) -
    g*((a+b+8-(a+4)-0)*(a+b+8+(a+4)-7)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+b+8-2)))^2 -
    (g*((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+4+1)*(a+4)) -
     g*((a+b+8-(a+4) - -1)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+4-3)*(a+b+8-2)))*
    (g*((a+b+8-(a+4)-3)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+b+8+(a+4)-2)) -
     g*((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+4+1)*(a+4)*(a+4-1)*(a+b+8-2)))=
    g^2*(((a+b+8-(a+4)-2)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+4+1) -
     (a+b+8-(a+4)-0)*(a+b+8+(a+4)-7)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+b+8-2))^2 -
    ((a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+4+1)*(a+4) -
     (a+b+8-(a+4) - -1)*(a+4+1)*(a+4)*(a+4-1)*(a+4-2)*(a+4-3)*(a+b+8-2))*
    ((a+b+8-(a+4)-3)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+b+8+(a+4)-5)*(a+b+8+(a+4)-4)*(a+b+8+(a+4)-3)*(a+b+8+(a+4)-2) -
     (a+b+8-(a+4)-1)*(a+b+8+(a+4)-7)*(a+b+8+(a+4)-6)*(a+4+1)*(a+4)*(a+4-1)*(a+b+8-2))):=by ring
   rw[hc];exact mul_nonneg (sq_nonneg _) r
lemma Ix {n j r:ℕ}(a:3<=j)(b:j+3<=n)(c:n-6< r):P n j r=0:=by
 unfold P;apply sum_eq_zero;intro i hi;rw[mem_range]at hi
 by_cases hi1:j-3< i
 . rw[G4 a hi1,zero_mul]
 . rw[G4 (by omega) (by omega:n-j - 3< r-i),mul_zero]
lemma Aj {n j:ℕ}(a:3<=j)(b:j+3<=n) : P n j (n-6)=C (j-3)*C (n-j - 3):=by
 unfold P;rw[sum_eq_single (j-3)]
 . have c:n-6 - (j-3)=n-j - 3:=(by omega);rw[c,Jd a,Jd (by omega)]
 . intro i hi hne;rw[mem_range]at hi
   by_cases hlt:i< j-3
   . rw[G4 (by omega) (by omega:n-j - 3< n-6 - i),mul_zero]
   . rw[G4 a (by omega:j-3< i),zero_mul]
 . intro hnot;exfalso;exact hnot (mem_range.mpr (by omega))
lemma Ak {n j:ℕ}(a:4<=j)(b:j+4<=n) : P n j (n-7)=2*C (j-3)*C (n-j - 3):=by
 unfold P;have c:range (n-7+1) ⊇ {j-4,j-3}:=by
  intro x hx;simp only[mem_insert,mem_singleton]at hx;rw[mem_range]
  rcases hx with rfl | rfl<;> omega
 rw[<- sum_subset c]
 . rw[sum_pair (by omega:j-4 ≠ j-3)];have e1:n-7 - (j-4)=n-j - 3:=(by omega);have e2:n-7 - (j-3)=n-j - 4:=(by omega);rw[e1,e2,O1 a,Jd (by omega),Jd (by omega),O1 (by omega)];ring
 . intro i hi hnot;rw[mem_range]at hi;simp only[mem_insert,mem_singleton,not_or]at hnot
   by_cases hlt:i< j-4
   . rw[G4 (by omega) (by omega:n-j - 3< n-7 - i),mul_zero]
   . rw[G4 (by omega) (by omega:j-3< i),zero_mul]
def Fpoly (n k:ℤ)(a b s:ℕ):ℤ:=(n-k - (2+a-b:ℤ))*(∏ j∈range (s-3 - a-b),(n+k-(s:ℤ)+(j+1:ℤ)))*(∏ j∈range (b+1),(k+1-(j:ℤ)))*(∏ j∈range a,(n-2 - (j:ℤ)))
def Fpoly_p1 (n k:ℤ)(a s:ℕ):ℤ:=(n-k - (3+a:ℤ))*(∏ j∈range (s-2 - a),(n+k-(s:ℤ)+(j+1:ℤ)))*(∏ j∈range a,(n-2 - (j:ℤ)))
lemma Ih (m d:ℕ)(a:d<=m) : ((m.descFactorial d:ℕ):ℤ)=∏ j∈range d,((m:ℤ)-(j:ℤ)):=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rw[Nat.descFactorial_succ,prod_range_succ,Nat.cast_mul,ih (by omega)];have b:((m-d:ℕ):ℤ)=(m:ℤ)-(d:ℤ):=(by omega);rw[b,mul_comm]
lemma Oa (lo d:ℕ) : (((lo+d).descFactorial d:ℕ):ℤ)=∏ j∈range d,((lo:ℤ)+(j+1:ℤ)):=by
 rw[Ih (lo+d) d (by omega)];rw[<- prod_range_reflect (fun j=>((lo:ℤ)+(j+1:ℤ))) d];apply prod_congr rfl;intro j hj;rw[mem_range]at hj;have a:((d-1 - j:ℕ):ℤ)=(d:ℤ)-1 - (j:ℤ):=(by omega);push_cast;rw[a];ring
lemma G1 (n k a b s:ℕ) (d:a+3<=n) (f:b<=k) (e:k-b<=n-a - 3) (g:a+b+3<=s) (c:s<=n+k) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*F (n-a) (k-b)= ((n+k-s).factorial:ℤ)*Fpoly n k a b s:=by
 have h:=Gz n k a (k-b) s d e (by omega) c (by omega);have p:n-a - 3+(k-b)=(n+k-s)+(s-3 - a-b):=(by omega);have l:n-a - 3+(k-b)-(n+k-s)=s-3 - a-b:=(by omega);have i:k+1-(k-b)=b+1:=(by omega);rw[l,i]at h;have q:(((n-a - 3+(k-b)).descFactorial (s-3 - a-b):ℕ):ℤ)=∏ j∈range (s-3 - a-b),((n:ℤ)+(k:ℤ)-(s:ℤ)+(j+1:ℤ)):=by
  rw[p,Oa];apply prod_congr rfl;intro j _;have r:((n+k-s:ℕ):ℤ)=(n:ℤ)+(k:ℤ)-(s:ℤ):=(by omega);rw[r]
 have t:(((k+1).descFactorial (b+1):ℕ):ℤ)=∏ j∈range (b+1),((k:ℤ)+1-(j:ℤ)):=by
  rw[Ih (k+1) (b+1) (by omega)];apply prod_congr rfl;intro j _;push_cast;ring
 have u:(((n-2).descFactorial a:ℕ):ℤ)=∏ j∈range a,((n:ℤ)-2 - (j:ℤ)):=by
  rw[Ih (n-2) a (by omega)];apply prod_congr rfl;intro j _
  have:((n-2:ℕ):ℤ)=(n:ℤ)-2:=by omega
  rw[this]
 have m:((n-a - 2-(k-b):ℕ):ℤ)=(n:ℤ)-(k:ℤ)-(2+a-b:ℤ):=(by omega);rw[q,t,u,m]at h;unfold Fpoly;linarith
lemma Xv (n k a s:ℕ) (c:a+3<=n) (d:k+1<=n-a - 3) (e:a+2<=s) (b:s<=n+k) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*F (n-a) (k+1)= ((n+k-s).factorial:ℤ)*Fpoly_p1 n k a s:=by
 have h:=Gz n k a (k+1) s c d (le_refl _) b (by omega);have l:n-a - 3+(k+1)=(n+k-s)+(s-2 - a):=(by omega);have g:n-a - 3+(k+1)-(n+k-s)=s-2 - a:=(by omega);have f:k+1-(k+1)=0:=(by omega);rw[g,f,Ip,mul_one]at h;have m:(((n-a - 3+(k+1)).descFactorial (s-2 - a):ℕ):ℤ)=∏ j∈range (s-2 - a),((n:ℤ)+(k:ℤ)-(s:ℤ)+(j+1:ℤ)):=by
  rw[l,Oa];apply prod_congr rfl;intro j _;have p:((n+k-s:ℕ):ℤ)=(n:ℤ)+(k:ℤ)-(s:ℤ):=(by omega);rw[p]
 have q:(((n-2).descFactorial a:ℕ):ℤ)=∏ j∈range a,((n:ℤ)-2 - (j:ℤ)):=by
  rw[Ih (n-2) a (by omega)];apply prod_congr rfl;intro j _
  have:((n-2:ℕ):ℤ)=(n:ℤ)-2:=by omega
  rw[this]
 have i:((n-a - 2-(k+1):ℕ):ℤ)=(n:ℤ)-(k:ℤ)-(3+a:ℤ):=(by omega);rw[m,q,i]at h;unfold Fpoly_p1;linarith
def Mpoly_m1 (n k:ℤ)(s:ℕ):ℤ:=Fpoly n k 0 2 s+Fpoly n k 1 1 s+Fpoly n k 1 2 s-2*Fpoly n k 1 3 s
def Mpoly_0 (n k:ℤ)(s:ℕ):ℤ:=Fpoly n k 0 1 s+Fpoly n k 1 0 s+Fpoly n k 1 1 s-2*Fpoly n k 1 2 s
def Mpoly_p1 (n k:ℤ)(s:ℕ):ℤ:=Fpoly n k 0 0 s+Fpoly_p1 n k 1 s+Fpoly n k 1 0 s-2*Fpoly n k 1 1 s
def Os (f:ℕ->P1):ℕ->P1 | 0=>[1] | k+1=>W (Os f k) (f k)
lemma Us (x:ℤ)(f:ℕ->P1):∀k,e1 x (Os f k)=∏ j∈range k,e1 x (f j)
 | 0=>by simp[Os,e1] | k+1=>by simp[Os,prod_range_succ,G8,Us x f k]
def Oz (n k:P1)(a b s:ℕ):P1:=W (W (W (Z (Z n k) [(2+(a:ℤ)-(b:ℤ))])
 (Os (fun j=>G0 (Z (G0 n k) [(s:ℤ)]) [((j:ℤ)+1)]) (s-3-a-b)))
 (Os (fun j=>Z (G0 k [1]) [(j:ℤ)]) (b+1)))
 (Os (fun j=>Z (Z n [2]) [(j:ℤ)]) a)
def Yi (n k:P1)(a s:ℕ):P1:=W (W (Z (Z n k) [(3+(a:ℤ))])
 (Os (fun j=>G0 (Z (G0 n k) [(s:ℤ)]) [((j:ℤ)+1)]) (s-2-a)))
 (Os (fun j=>Z (Z n [2]) [(j:ℤ)]) a)
def Iu (n k:P1)(s:ℕ):P1:=Z (G0 (G0 (Oz n k 0 2 s) (Oz n k 1 1 s)) (Oz n k 1 2 s)) (W [2] (Oz n k 1 3 s))
def Jg (n k:P1)(s:ℕ):P1:=Z (G0 (G0 (Oz n k 0 1 s) (Oz n k 1 0 s)) (Oz n k 1 1 s)) (W [2] (Oz n k 1 2 s))
def Iv (n k:P1)(s:ℕ):P1:=Z (G0 (G0 (Oz n k 0 0 s) (Yi n k 1 s)) (Oz n k 1 0 s)) (W [2] (Oz n k 1 1 s))
lemma Oj (x:ℤ)(n k:P1)(a b s:ℕ):e1 x (Oz n k a b s)=Fpoly (e1 x n) (e1 x k) a b s:=by unfold Oz Fpoly;simp only[G8,G9,G7,Us,Gb]
lemma B8 (x:ℤ)(n k:P1)(a s:ℕ):e1 x (Yi n k a s)=Fpoly_p1 (e1 x n) (e1 x k) a s:=by unfold Yi Fpoly_p1;simp only[G8,G9,G7,Us,Gb]
lemma If (x:ℤ)(n k:P1)(s:ℕ):e1 x (Iu n k s)=Mpoly_m1 (e1 x n) (e1 x k) s:=by unfold Iu Mpoly_m1;simp only[G9,G7,G8,Oj,Gb]
lemma Iq (x:ℤ)(n k:P1)(s:ℕ):e1 x (Jg n k s)=Mpoly_0 (e1 x n) (e1 x k) s:=by unfold Jg Mpoly_0;simp only[G9,G7,G8,Oj,Gb]
lemma Ig (x:ℤ)(n k:P1)(s:ℕ):e1 x (Iv n k s)=Mpoly_p1 (e1 x n) (e1 x k) s:=by unfold Iv Mpoly_p1;simp only[G9,G7,G8,Oj,B8,Gb]
def Ot (f:ℕ->P2):ℕ->P2 | 0=>[[1]] | k+1=>I (Ot f k) (f k)
lemma Ut (x y:ℤ)(f:ℕ->P2):∀k,e2 x y (Ot f k)=∏ j∈range k,e2 x y (f j)
 | 0=>by simp[Ot,e2,e1] | k+1=>by simp[Ot,prod_range_succ,Gk,Ut x y f k]
def S0 (n k:P2)(a b s:ℕ):P2:=I (I (I (V (V n k) [[(2+(a:ℤ)-(b:ℤ))]])
 (Ot (fun j=>J (V (J n k) [[(s:ℤ)]]) [[((j:ℤ)+1)]]) (s-3-a-b)))
 (Ot (fun j=>V (J k [[1]]) [[(j:ℤ)]]) (b+1)))
 (Ot (fun j=>V (V n [[2]]) [[(j:ℤ)]]) a)
def Yj (n k:P2)(a s:ℕ):P2:=I (I (V (V n k) [[(3+(a:ℤ))]])
 (Ot (fun j=>J (V (J n k) [[(s:ℤ)]]) [[((j:ℤ)+1)]]) (s-2-a)))
 (Ot (fun j=>V (V n [[2]]) [[(j:ℤ)]]) a)
def R9 (n k:P2)(s:ℕ):P2:=V (J (J (S0 n k 0 2 s) (S0 n k 1 1 s)) (S0 n k 1 2 s)) (I [[2]] (S0 n k 1 3 s))
def Uu (n k:P2)(s:ℕ):P2:=V (J (J (S0 n k 0 1 s) (S0 n k 1 0 s)) (S0 n k 1 1 s)) (I [[2]] (S0 n k 1 2 s))
def Ra (n k:P2)(s:ℕ):P2:=V (J (J (S0 n k 0 0 s) (Yj n k 1 s)) (S0 n k 1 0 s)) (I [[2]] (S0 n k 1 1 s))
lemma Hy (x y:ℤ)(n k:P2)(a b s:ℕ):e2 x y (S0 n k a b s)=Fpoly (e2 x y n) (e2 x y k) a b s:=by unfold S0 Fpoly;simp only[Gk,Ga,Gj,Ut,Gq]
lemma B9 (x y:ℤ)(n k:P2)(a s:ℕ):e2 x y (Yj n k a s)=Fpoly_p1 (e2 x y n) (e2 x y k) a s:=by unfold Yj Fpoly_p1;simp only[Gk,Ga,Gj,Ut,Gq]
lemma Vv (x y:ℤ)(n k:P2)(s:ℕ):e2 x y (R9 n k s)=Mpoly_m1 (e2 x y n) (e2 x y k) s:=by unfold R9 Mpoly_m1;simp only[Ga,Gj,Gk,Hy,Gq]
lemma S1 (x y:ℤ)(n k:P2)(s:ℕ):e2 x y (Uu n k s)=Mpoly_0 (e2 x y n) (e2 x y k) s:=by unfold Uu Mpoly_0;simp only[Ga,Gj,Gk,Hy,Gq]
lemma Vw (x y:ℤ)(n k:P2)(s:ℕ):e2 x y (Ra n k s)=Mpoly_p1 (e2 x y n) (e2 x y k) s:=by unfold Ra Mpoly_p1;simp only[Ga,Gj,Gk,Hy,B9,Gq]
lemma I8 {n k s:ℕ}(b:3<=k)(c:k<=n-5)(d:7<=s)(a:s<=n+k) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*M n (k-1)= ((n+k-s).factorial:ℤ)*Mpoly_m1 n k s:=by
 unfold M shift Mpoly_m1;simp only[show 1<=k-1 by omega,show 2<=k-1 by omega,↓reduceIte,show k-1 - 1=k-2 by omega,show k-1 - 2=k-3 by omega];have e:=G1 n k 0 2 s (by omega) (by omega) (by omega) (by omega) a;have f:=G1 n k 1 1 s (by omega) (by omega) (by omega) (by omega) a;have g:=G1 n k 1 2 s (by omega) (by omega) (by omega) (by omega) a;have h:=G1 n k 1 3 s (by omega) (by omega) (by omega) (by omega) a;rw[Nat.sub_zero]at e;linarith
lemma I6 {n k s:ℕ}(b:2<=k)(c:k<=n-4)(d:6<=s)(a:s<=n+k) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*M n k= ((n+k-s).factorial:ℤ)*Mpoly_0 n k s:=by
 unfold M shift Mpoly_0;simp only[show 1<=k by omega,show 2<=k by omega,↓reduceIte];have e:=G1 n k 0 1 s (by omega) (by omega) (by omega) (by omega) a;have f:=G1 n k 1 0 s (by omega) (by omega) (by omega) (by omega) a;have g:=G1 n k 1 1 s (by omega) (by omega) (by omega) (by omega) a;have h:=G1 n k 1 2 s (by omega) (by omega) (by omega) (by omega) a;rw[Nat.sub_zero]at e f;linarith
lemma I9 {n k s:ℕ}(b:1<=k)(c:k<=n-5)(d:5<=s)(a:s<=n+k) : ((k+1).factorial:ℤ)*((n-2).factorial:ℤ)*M n (k+1)= ((n+k-s).factorial:ℤ)*Mpoly_p1 n k s:=by
 unfold M shift Mpoly_p1;simp only[show 1<=k+1 by omega,show 2<=k+1 by omega,↓reduceIte,show k+1-1=k by omega,show k+1-2=k-1 by omega];have e:=G1 n k 0 0 s (by omega) (by omega) (by omega) (by omega) a;have g:=Xv n k 1 s (by omega) (by omega) (by omega) a;have f:=G1 n k 1 0 s (by omega) (by omega) (by omega) (by omega) a;have h:=G1 n k 1 1 s (by omega) (by omega) (by omega) (by omega) a;simp only[Nat.sub_zero]at e f;linarith
theorem Al {n j:ℕ}(c:18<=n)(a:3<=j)(b:2*j<=n) : N n j (n-3 - 1)*N n j (n-3+1)<=N n j (n-3)^2:=by
 have hΔ4:Δ n j (n-4)=- (C (j-3)*C (n-j - 3)):=by
  unfold Δ shift;simp only[show 1<=n-4 by omega,show 2<=n-4 by omega,↓reduceIte,show n-4 - 1=n-5 by omega,show n-4 - 2=n-6 by omega];rw[Ix a (by omega) (by omega),Aj a (by omega)];ring
 have hΔ3:Δ n j (n-3)=0:=by
  unfold Δ shift;simp only[show 1<=n-3 by omega,show 2<=n-3 by omega,↓reduceIte,show n-3 - 1=n-4 by omega,show n-3 - 2=n-5 by omega];rw[Ix a (by omega) (by omega),Ix a (by omega) (by omega)];ring
 have hΔ2:Δ n j (n-2)=0:=by
  unfold Δ shift;simp only[show 1<=n-2 by omega,show 2<=n-2 by omega,↓reduceIte,show n-2 - 1=n-3 by omega,show n-2 - 2=n-4 by omega];rw[Ix a (by omega) (by omega),Ix a (by omega) (by omega)];ring
 have e1:n-3 - 1=n-4:=(by omega);have e2:n-3+1=n-2:=(by omega);rw[e1,e2,D1Δ,D1Δ,D1Δ,hΔ4,hΔ3,hΔ2];have y:C (j-3)*C (n-j - 3)<=C (n-6):=by
  have h:=Y7 (j-3) (n-j - 3);have z:j-3+(n-j - 3)=n-6:=(by omega);rw[z]at h;exact h
 have h5:0<=M n (n-2):=Go (by omega) (by omega)
 suffices h:(M n (n-4)+C (n-6))*M n (n-2)<=M n (n-3)^2 by nlinarith
 set d:ℤ:=((n-3+1).factorial:ℤ)*((n-2).factorial:ℤ);set e:ℤ:=((n+(n-3)-9).factorial:ℤ);have f:0< d:=(by positivity);set x:ℤ:=(n:ℤ)-18;have hx:0<=x:=(by omega);have g:(n:ℤ)=x+18:=by omega
 suffices h0:0<=d^2*(M n (n-3)^2-(M n (n-4)+C (n-6))*M n (n-2)) by
  have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos f);linarith
 have m:d^2*(M n (n-3)^2-(M n (n-4)+C (n-6))*M n (n-2))=(d*M n (n-3))^2-(d*M n (n-4)+d*C (n-6))*(d*M n (n-2)):=(by ring);rw[m];have s:d*M n (n-4)=e*Mpoly_m1 n ((n-3:ℕ):ℤ) 9:=by
  unfold M shift Mpoly_m1;simp only[show 1<=n-4 by omega,show 2<=n-4 by omega,↓reduceIte,show n-4 - 1=n-5 by omega,show n-4 - 2=n-6 by omega];have p:=G1 n (n-3) 0 2 9 (by omega) (by omega) (by omega) (by omega) (by omega);have h2:=G1 n (n-3) 1 1 9 (by omega) (by omega) (by omega) (by omega) (by omega);have t:=G1 n (n-3) 1 2 9 (by omega) (by omega) (by omega) (by omega) (by omega);have q:=G1 n (n-3) 1 3 9 (by omega) (by omega) (by omega) (by omega) (by omega);rw[Nat.sub_zero,show n-3 - 2=n-5 by omega]at p;rw[show n-3 - 1=n-4 by omega]at h2;rw[show n-3 - 2=n-5 by omega]at t;rw[show n-3 - 3=n-6 by omega]at q;linarith
 have u:d*M n (n-3)=e*(Fpoly n ((n-3:ℕ):ℤ) 0 1 9+Fpoly n ((n-3:ℕ):ℤ) 1 1 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 2 9):=by
  unfold M shift;simp only[show 1<=n-3 by omega,show 2<=n-3 by omega,↓reduceIte,show n-3 - 1=n-4 by omega,show n-3 - 2=n-5 by omega];rw[G4 (by omega) (by omega:n-1 - 3< n-3),add_zero];have p:=G1 n (n-3) 0 1 9 (by omega) (by omega) (by omega) (by omega) (by omega);have t:=G1 n (n-3) 1 1 9 (by omega) (by omega) (by omega) (by omega) (by omega);have q:=G1 n (n-3) 1 2 9 (by omega) (by omega) (by omega) (by omega) (by omega);rw[Nat.sub_zero,show n-3 - 1=n-4 by omega]at p;rw[show n-3 - 1=n-4 by omega]at t;rw[show n-3 - 2=n-5 by omega]at q;linarith
 have w:d*M n (n-2)=e*(Fpoly n ((n-3:ℕ):ℤ) 0 0 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 1 9):=by
  unfold M shift;simp only[show 1<=n-2 by omega,show 2<=n-2 by omega,↓reduceIte,show n-2 - 1=n-3 by omega,show n-2 - 2=n-4 by omega];rw[G4 (by omega) (by omega:n-1 - 3< n-2),G4 (by omega) (by omega:n-1 - 3< n-3)];have p:=G1 n (n-3) 0 0 9 (by omega) (by omega) (by omega) (by omega) (by omega);have q:=G1 n (n-3) 1 1 9 (by omega) (by omega) (by omega) (by omega) (by omega);simp only[Nat.sub_zero]at p;rw[show n-3 - 1=n-4 by omega]at q;linarith
 have r:d*C (n-6)=e*Fpoly n ((n-3:ℕ):ℤ) 3 3 9:=by
  rw[show n-6=n-3 - 3 by omega,<- Jd (v:=n-3) (by omega)];exact G1 n (n-3) 3 3 9 (by omega) (by omega) (by omega) (by omega) (by omega)
 rw[s,u,w,r];have i:=Ah x hx;have k:(e*(Fpoly n ((n-3:ℕ):ℤ) 0 1 9+Fpoly n ((n-3:ℕ):ℤ) 1 1 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 2 9))^2 -
  (e*Mpoly_m1 n ((n-3:ℕ):ℤ) 9+e*Fpoly n ((n-3:ℕ):ℤ) 3 3 9)*(e*(Fpoly n ((n-3:ℕ):ℤ) 0 0 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 1 9))=
  e^2*((Fpoly n ((n-3:ℕ):ℤ) 0 1 9+Fpoly n ((n-3:ℕ):ℤ) 1 1 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 2 9)^2 -
   (Mpoly_m1 n ((n-3:ℕ):ℤ) 9+Fpoly n ((n-3:ℕ):ℤ) 3 3 9)*(Fpoly n ((n-3:ℕ):ℤ) 0 0 9-2*Fpoly n ((n-3:ℕ):ℤ) 1 1 9)):=by ring
 rw[k];apply mul_nonneg (sq_nonneg _);have l:((n-3:ℕ):ℤ)=x+15:=(by omega);unfold Mpoly_m1 Fpoly;simp only[prod_range_succ,prod_range_zero,one_mul,mul_one];rw[g,l];exact le_trans i (le_of_eq (by ring))
theorem Am {n j:ℕ}(c:18<=n)(a:3<=j)(b:2*j<=n) : N n j (n-4 - 1)*N n j (n-4+1)<=N n j (n-4)^2:=by
 have e1:n-4 - 1=n-5:=(by omega);have e2:n-4+1=n-3:=(by omega);rw[e1,e2,D1Δ,D1Δ,D1Δ];have hΔ4:Δ n j (n-4)=- (C (j-3)*C (n-j - 3)):=by
  unfold Δ shift;simp only[show 1<=n-4 by omega,show 2<=n-4 by omega,↓reduceIte,show n-4 - 1=n-5 by omega,show n-4 - 2=n-6 by omega];rw[Ix a (by omega) (by omega),Aj a (by omega)];ring
 have hΔ3:Δ n j (n-3)=0:=by
  unfold Δ shift;simp only[show 1<=n-3 by omega,show 2<=n-3 by omega,↓reduceIte,show n-3 - 1=n-4 by omega,show n-3 - 2=n-5 by omega];rw[Ix a (by omega) (by omega),Ix a (by omega) (by omega)];ring
 have hΔ5:Δ n j (n-5)=if j=3 then 0 else-(C (j-3)*C (n-j - 3)):=by
  unfold Δ shift;simp only[show 1<=n-5 by omega,show 2<=n-5 by omega,↓reduceIte,show n-5 - 1=n-6 by omega,show n-5 - 2=n-7 by omega];rw[Aj a (by omega)]
  by_cases hj3:j=3
  . subst hj3;have q:C 0=1:=(by simp[C,I3]);simp only[↓reduceIte,Yt,Nat.sub_self,q,one_mul];rw[show n-7=n-3 - 4 by omega,O1 (v:=n-3) (by omega)];ring
  . simp only[hj3,↓reduceIte];rw[Ak (by omega) (by omega)];ring
 set d:ℤ:=((n-4+1).factorial:ℤ)*((n-2).factorial:ℤ);set e:ℤ:=((n+(n-4)-8).factorial:ℤ);have g:0< d:=(by positivity);set x:ℤ:=(n:ℤ)-18;have z:0<=x:=(by omega);have h:(n:ℤ)=x+18:=(by omega);have i:((n-4:ℕ):ℤ)=x+14:=(by omega);have r:d*M n (n-5)=e*Mpoly_m1 n ((n-4:ℕ):ℤ) 8:=by
  unfold M shift Mpoly_m1;simp only[show 1<=n-5 by omega,show 2<=n-5 by omega,↓reduceIte,show n-5 - 1=n-6 by omega,show n-5 - 2=n-7 by omega];have t:=G1 n (n-4) 0 2 8 (by omega) (by omega) (by omega) (by omega) (by omega);have h2:=G1 n (n-4) 1 1 8 (by omega) (by omega) (by omega) (by omega) (by omega);have u:=G1 n (n-4) 1 2 8 (by omega) (by omega) (by omega) (by omega) (by omega);have w:=G1 n (n-4) 1 3 8 (by omega) (by omega) (by omega) (by omega) (by omega);rw[Nat.sub_zero,show n-4 - 2=n-6 by omega]at t;rw[show n-4 - 1=n-5 by omega]at h2;rw[show n-4 - 2=n-6 by omega]at u;rw[show n-4 - 3=n-7 by omega]at w;linarith
 have m:d*M n (n-4)=e*Mpoly_0 n ((n-4:ℕ):ℤ) 8:=I6 (n:=n) (k:=n-4) (s:=8) (by omega) (by omega) (by omega) (by omega);have p:d*M n (n-3)=e*(Fpoly n ((n-4:ℕ):ℤ) 0 0 8+Fpoly n ((n-4:ℕ):ℤ) 1 0 8-2*Fpoly n ((n-4:ℕ):ℤ) 1 1 8):=by
  unfold M shift;simp only[show 1<=n-3 by omega,show 2<=n-3 by omega,↓reduceIte,show n-3 - 1=n-4 by omega,show n-3 - 2=n-5 by omega];rw[G4 (by omega) (by omega:n-1 - 3< n-3),add_zero];have t:=G1 n (n-4) 0 0 8 (by omega) (by omega) (by omega) (by omega) (by omega);have u:=G1 n (n-4) 1 0 8 (by omega) (by omega) (by omega) (by omega) (by omega);have w:=G1 n (n-4) 1 1 8 (by omega) (by omega) (by omega) (by omega) (by omega);simp only[Nat.sub_zero]at t u;rw[show n-4 - 1=n-5 by omega]at w;linarith
 have h5:0<=M n (n-4)^2-M n (n-5)*M n (n-3):=by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos g);have l:d^2*(M n (n-4)^2-M n (n-5)*M n (n-3))=(d*M n (n-4))^2-(d*M n (n-5))*(d*M n (n-3)):=(by ring);rw[l,r,m,p];have y:(e*Mpoly_0 n ((n-4:ℕ):ℤ) 8)^2 -
   (e*Mpoly_m1 n ((n-4:ℕ):ℤ) 8)*(e*(Fpoly n ((n-4:ℕ):ℤ) 0 0 8+Fpoly n ((n-4:ℕ):ℤ) 1 0 8-2*Fpoly n ((n-4:ℕ):ℤ) 1 1 8))=
   e^2*(Mpoly_0 n ((n-4:ℕ):ℤ) 8^2 -
    Mpoly_m1 n ((n-4:ℕ):ℤ) 8*(Fpoly n ((n-4:ℕ):ℤ) 0 0 8+Fpoly n ((n-4:ℕ):ℤ) 1 0 8-2*Fpoly n ((n-4:ℕ):ℤ) 1 1 8)):=by ring
  rw[y];apply mul_nonneg (sq_nonneg _);have f:=Xt x z;unfold Mpoly_0 Mpoly_m1 Fpoly;simp only[prod_range_succ,prod_range_zero,one_mul,mul_one];rw[h,i];exact le_trans f (le_of_eq (by ring))
 have h6:M n (n-3)<=2*M n (n-4):=by
  suffices h0:0<=d*(2*M n (n-4)-M n (n-3)) by
   have:=nonneg_of_mul_nonneg_right h0 g;linarith
  have l:d*(2*M n (n-4)-M n (n-3))=2*(d*M n (n-4))-d*M n (n-3):=(by ring);rw[l,m,p];have y:2*(e*Mpoly_0 n ((n-4:ℕ):ℤ) 8) -
   e*(Fpoly n ((n-4:ℕ):ℤ) 0 0 8+Fpoly n ((n-4:ℕ):ℤ) 1 0 8-2*Fpoly n ((n-4:ℕ):ℤ) 1 1 8)=
   e*(2*Mpoly_0 n ((n-4:ℕ):ℤ) 8-(Fpoly n ((n-4:ℕ):ℤ) 0 0 8+Fpoly n ((n-4:ℕ):ℤ) 1 0 8-2*Fpoly n ((n-4:ℕ):ℤ) 1 1 8)):=by ring
  rw[y];apply mul_nonneg (by positivity);have f:=Xu x z;unfold Mpoly_0 Fpoly;simp only[prod_range_succ,prod_range_zero,one_mul,mul_one];rw[h,i];exact le_trans f (le_of_eq (by ring))
 have hX:0<=C (j-3)*C (n-j - 3):=mul_nonneg (Ie _) (Ie _);have h7:0<=M n (n-4):=Go (by omega) (by omega);rw[hΔ4,hΔ3,hΔ5];split_ifs
 . nlinarith
 . nlinarith
lemma Ke (u w:ℕ->ℤ)(a:∀ i,0<=u i)(b:∀ i,0<=w i)(m D:ℕ) : ∑ p∈range (D+1), ((m*p+m+D:ℕ):ℤ)*u (p+1)*w (D-p)+ ∑ p∈range (D+1), ((m*(D-p)+m+D:ℕ):ℤ)*u p*w (D-p+1)<= ((m*D+m+2*D:ℕ):ℤ)*∑ p∈range (D+2),u p*w (D+1-p):=by
 have d:∑ p∈range (D+1),((m*p+m+D:ℕ):ℤ)*u (p+1)*w (D-p)=∑ r∈range (D+2),(if 1<=r then ((m*(r-1)+m+D:ℕ):ℤ) else 0)*u r*w (D+1-r):=by
  symm;rw[sum_range_succ'];have j:¬ (1:ℕ)<=0:=(by omega);rw[if_neg j,zero_mul,zero_mul,add_zero];apply sum_congr rfl;intro p _;simp only[show 1<=p+1 by omega,↓reduceIte,Nat.add_sub_cancel,show D+1-(p+1)=D-p by omega]
 have e:∑ p∈range (D+1),((m*(D-p)+m+D:ℕ):ℤ)*u p*w (D-p+1)=∑ r∈range (D+2),(if r<=D then ((m*(D-r)+m+D:ℕ):ℤ) else 0)*u r*w (D+1-r):=by
  symm;rw[sum_range_succ];have f:¬ D+1<=D:=(by omega);rw[if_neg f,zero_mul,zero_mul,add_zero];apply sum_congr rfl;intro p hp;rw[mem_range]at hp;simp only[show p<=D by omega,↓reduceIte,show D+1-p=D-p+1 by omega]
 rw[d,e,<- sum_add_distrib,mul_sum];apply sum_le_sum;intro r hr;rw[mem_range]at hr;have c:0<=u r*w (D+1-r):=mul_nonneg (a r) (b _);have g:(if 1<=r then ((m*(r-1)+m+D:ℕ):ℤ) else 0)+(if r<=D then ((m*(D-r)+m+D:ℕ):ℤ) else 0)<=((m*D+m+2*D:ℕ):ℤ):=by
  split_ifs with h1 h2
  . have:m*(r-1)+m+D+(m*(D-r)+m+D)=m*D+m+2*D:=by
     have h:r-1+(D-r)+1=D:=by omega
     calc m*(r-1)+m+D+(m*(D-r)+m+D)
           =m*(r-1+(D-r)+1)+m+2*D:=by ring
      _=m*D+m+2*D:=by rw[h]
    omega
  . have:r=D+1:=by omega
    subst this;simp only[Nat.add_sub_cancel];omega
  . have:r=0:=by omega
    subst this;simp only[Nat.sub_zero];omega
  . omega
 calc (if 1<=r then ((m*(r-1)+m+D:ℕ):ℤ) else 0)*u r*w (D+1-r)+(if r<=D then ((m*(D-r)+m+D:ℕ):ℤ) else 0)*u r*w (D+1-r)
       =((if 1<=r then ((m*(r-1)+m+D:ℕ):ℤ) else 0)+(if r<=D then ((m*(D-r)+m+D:ℕ):ℤ) else 0))*(u r*w (D+1-r)):=by ring
  _<=((m*D+m+2*D:ℕ):ℤ)*(u r*w (D+1-r)):=mul_le_mul_of_nonneg_right g c
lemma Kf (u w:ℕ->ℤ)(_hu:∀ i,0<=u i)(_hw:∀ i,0<=w i)(D:ℕ) : ∑ p∈range (D+1), (if 1<=p then ((p+1:ℕ):ℤ)*u (p-1)*w (D-p) else 0)+ ∑ p∈range (D+1), (if 1<=D-p then ((D-p+1:ℕ):ℤ)*u p*w (D-p - 1) else 0)<= ((D+3:ℕ):ℤ)*(if 1<=D then ∑ r∈range D,u r*w (D-1 - r) else 0):=by
 rcases D with _ | D
 . simp
 . simp only[show 1<=D+1 by omega,↓reduceIte,Nat.add_sub_cancel];have a:∑ p∈range (D+2),(if 1<=p then ((p+1:ℕ):ℤ)*u (p-1)*w (D+1-p) else 0)=∑ r∈range (D+1),((r+2:ℕ):ℤ)*u r*w (D-r):=by
    rw[sum_range_succ'];simp only[show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero];apply sum_congr rfl;intro r _;simp only[show 1<=r+1 by omega,↓reduceIte,Nat.add_sub_cancel,show D+1-(r+1)=D-r by omega,show r+1+1=r+2 by omega]
   have b:∑ p∈range (D+2),(if 1<=D+1-p then ((D+1-p+1:ℕ):ℤ)*u p*w (D+1-p - 1) else 0)=∑ r∈range (D+1),((D-r+2:ℕ):ℤ)*u r*w (D-r):=by
    rw[sum_range_succ];simp only[show ¬ 1<=D+1-(D+1) by omega,↓reduceIte,add_zero];apply sum_congr rfl;intro r hr;rw[mem_range]at hr;simp only[show 1<=D+1-r by omega,↓reduceIte,show D+1-r - 1=D-r by omega,show D+1-r+1=D-r+2 by omega]
   rw[a,b,<- sum_add_distrib,mul_sum];apply sum_le_sum;intro r hr;rw[mem_range]at hr;have c:((r+2:ℕ):ℤ)+((D-r+2:ℕ):ℤ)=((D+1+3:ℕ):ℤ):=by omega
   exact le_of_eq (by
    calc ((r+2:ℕ):ℤ)*u r*w (D-r)+((D-r+2:ℕ):ℤ)*u r*w (D-r)
          =(((r+2:ℕ):ℤ)+((D-r+2:ℕ):ℤ))*(u r*w (D-r)):=by ring
     _=((D+1+3:ℕ):ℤ)*(u r*w (D-r)):=by rw[c])
lemma Rj {m mp D q:ℕ}(b:D+2<=m)(c:q<=D)(a:m-1<=mp) :
 let mZ:Q:=m;let mpZ:Q:=mp;let DZ:Q:=D;let qZ:Q:=q
 let u12:Q:=(DZ+2)*(2*mZ-DZ-1)/((DZ+3)*(mZ-DZ-1))
 let u32:Q:=(DZ+4)*(mZ-DZ-2)/((DZ+3)*(2*mZ-DZ-2))
 let h:=fun (x:Q)=> (mZ*qZ+mZ+DZ)*(qZ+2)*(x-qZ)/((qZ+1)*(2*x-qZ)*(mZ*DZ+mZ+2*DZ))*u12+(if 1<=q then qZ*(2*x+1-qZ)/((x+1-qZ)*(DZ+3))*u32 else 0)
 h (mZ-1)<=h mpZ:=by
 intro mZ mpZ DZ qZ u12 u32 h
 rcases q with _ | q'
 ·
  have hc:(0:Q)< mZ-1:=by
   have:(1:Q)< mZ:=by simp only[mZ];exact_mod_cast (show 1< m by omega)
   linarith
  have hd:(0:Q)< mpZ:=by simp only[mpZ];exact_mod_cast (show 0< mp by omega)
  simp only[h,qZ,Nat.cast_zero,sub_zero,show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero]
  have:(mZ*0+mZ+DZ)*(0+2)*(mZ-1) /
   ((0+1)*(2*(mZ-1))*(mZ*DZ+mZ+2*DZ))=
   (mZ*0+mZ+DZ)*(0+2)*mpZ /
    ((0+1)*(2*mpZ)*(mZ*DZ+mZ+2*DZ)):=by
   have hn:mZ-1 ≠ 0:=hc.ne';have ho:mpZ ≠ 0:=hd.ne';have hl:mZ*DZ+mZ+2*DZ ≠ 0:=by
    have:(0:Q)< mZ:=by linarith
    positivity
   field_simp
  rw[this]
 . rcases q' with _ | q2
   ·
    simp only[h,qZ,Nat.zero_add,Nat.cast_one,show (1:ℕ)<=1 by omega,↓reduceIte];have hc:(1:Q)< mZ-1:=by
     have:(2:Q)< mZ:=by simp only[mZ];exact_mod_cast (show 2< m by omega)
     linarith
    have ht:(1:Q)< mpZ:=by simp only[mpZ];exact_mod_cast (show 1< mp by omega)
    have hu:mZ-1<=mpZ:=by
     simp only[mZ,mpZ]
     have:(m-1:ℕ)<=mp:=a
     have n:G (m-1)=(m:Q)-1:=by
      (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
     rw[<- n];exact_mod_cast this
    have e2:(1:Q)*(2*(mZ-1)+1-1)/((mZ-1+1-1)*(DZ+3))=(1:Q)*(2*mpZ+1-1)/((mpZ+1-1)*(DZ+3)):=by
     have n:mZ-1+1-1 ≠ 0:=(by linarith);have y:mpZ+1-1 ≠ 0:=(by linarith);have h3:DZ+3 ≠ 0:=(by positivity);field_simp;ring
    rw[e2]
    suffices n:(mZ-1 - 1)/(2*(mZ-1)-1)<=(mpZ-1)/(2*mpZ-1) by
     have hA:0<=(mZ*1+mZ+DZ)*(1+2)/((1+1)*(mZ*DZ+mZ+2*DZ))*u12:=by
      have:(0:Q)< mZ-DZ-1:=by
       have:DZ+2<=mZ:=by simp only[mZ,DZ];exact_mod_cast b
       linarith
      have:(0:Q)<=2*mZ-DZ-1:=by linarith
      simp only[u12];positivity
     have w:∀ x:Q,(mZ*1+mZ+DZ)*(1+2)*(x-1) /
      ((1+1)*(2*x-1)*(mZ*DZ+mZ+2*DZ))*u12=
      ((mZ*1+mZ+DZ)*(1+2)/((1+1)*(mZ*DZ+mZ+2*DZ))*u12)*
      ((x-1)/(2*x-1)):=fun x=> by
      symm;rw[mul_right_comm _ u12,div_mul_div_comm];congr 2;ring
     rw[w (mZ-1),w mpZ];linarith [mul_le_mul_of_nonneg_left n hA]
    rw[div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
   ·
    simp only[h,show 1<=q2+2 by omega,↓reduceIte];have p:0<=mpZ-(mZ-1):=by
     simp only[mZ,mpZ];have n:G (m-1)=(m:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
     rw[<- n];have:G (m-1)<=(mp:Q):=by (try dsimp[G]);exact_mod_cast a
     linarith
    have hv:qZ+2<=mZ:=by simp only[mZ,qZ];exact_mod_cast (show q2+2+2<=m by omega)
    have hw:DZ+2<=mZ:=by simp only[mZ,DZ];exact_mod_cast b
    have hm:(2:Q)<=qZ:=by simp only[qZ];exact_mod_cast (show 2<=q2+2 by omega)
    have z:(0:Q)<2*(mZ-1)-qZ:=(by linarith);have he:(0:Q)<2*mpZ-qZ:=(by linarith);have hf:(0:Q)<(mZ-1)+1-qZ:=(by linarith);have h0:(0:Q)< mpZ+1-qZ:=(by linarith);have e1:(mpZ-qZ)/(2*mpZ-qZ)-((mZ-1)-qZ)/(2*(mZ-1)-qZ)=(mpZ-(mZ-1))*qZ/((2*mpZ-qZ)*(2*(mZ-1)-qZ)):=by
     have s:2*mpZ-qZ ≠ 0:=he.ne';have t:2*(mZ-1)-qZ ≠ 0:=z.ne';rw[div_sub_div _ _ s t];congr 1;ring
    have e2:(2*mpZ+1-qZ)/(mpZ+1-qZ)-(2*(mZ-1)+1-qZ)/((mZ-1)+1-qZ)=- ((mpZ-(mZ-1))*(qZ-1)/((mpZ+1-qZ)*((mZ-1)+1-qZ))):=by
     have s:mpZ+1-qZ ≠ 0:=h0.ne';have t:(mZ-1)+1-qZ ≠ 0:=hf.ne';rw[div_sub_div _ _ s t,<- neg_div];congr 1;ring
    set f:Q:=(mZ*qZ+mZ+DZ)*(qZ+2)/((qZ+1)*(mZ*DZ+mZ+2*DZ))*u12;set e:Q:=qZ/(DZ+3)*u32;have hb :
     ((mZ*qZ+mZ+DZ)*(qZ+2)*(mpZ-qZ)/((qZ+1)*(2*mpZ-qZ)*(mZ*DZ+mZ+2*DZ))*u12+qZ*(2*mpZ+1-qZ)/((mpZ+1-qZ)*(DZ+3))*u32) -
     ((mZ*qZ+mZ+DZ)*(qZ+2)*(mZ-1 - qZ)/((qZ+1)*(2*(mZ-1)-qZ)*(mZ*DZ+mZ+2*DZ))*u12+qZ*(2*(mZ-1)+1-qZ)/((mZ-1+1-qZ)*(DZ+3))*u32)=
     (mpZ-(mZ-1))*(f*qZ/((2*mpZ-qZ)*(2*(mZ-1)-qZ)) -
      e*(qZ-1)/((mpZ+1-qZ)*((mZ-1)+1-qZ))):=by
     have hg:∀ x:Q,(mZ*qZ+mZ+DZ)*(qZ+2)*(x-qZ) /
      ((qZ+1)*(2*x-qZ)*(mZ*DZ+mZ+2*DZ))*u12=f*((x-qZ)/(2*x-qZ)):=
      fun x=> by symm;simp only[f];rw[mul_right_comm _ u12,div_mul_div_comm];congr 2;ring
     have hh:∀ x:Q,qZ*(2*x+1-qZ)/((x+1-qZ)*(DZ+3))*u32=e*((2*x+1-qZ)/(x+1-qZ)):=fun x=> by symm;simp only[e];rw[mul_right_comm _ u32,div_mul_div_comm];congr 2;ring
     rw[hg mpZ,hg (mZ-1),hh mpZ,hh (mZ-1)];have h6:f*((mpZ-qZ)/(2*mpZ-qZ))+e*((2*mpZ+1-qZ)/(mpZ+1-qZ)) -
      (f*((mZ-1 - qZ)/(2*(mZ-1)-qZ))+e*((2*(mZ-1)+1-qZ)/(mZ-1+1-qZ)))=
      f*((mpZ-qZ)/(2*mpZ-qZ)-((mZ-1)-qZ)/(2*(mZ-1)-qZ))+
      e*((2*mpZ+1-qZ)/(mpZ+1-qZ)-(2*(mZ-1)+1-qZ)/((mZ-1)+1-qZ)):=by ring
     rw[h6,e1,e2];ring
    suffices hbr:0<=f*qZ/((2*mpZ-qZ)*(2*(mZ-1)-qZ)) -
     e*(qZ-1)/((mpZ+1-qZ)*((mZ-1)+1-qZ)) by
     linarith [mul_nonneg p hbr]
    have hi:(2*mpZ-qZ)*((mZ-1)+1-qZ)<=(2*(mZ-1)-qZ)*(mpZ+1-qZ):=by
     nlinarith
    have hp:0<=e*(qZ-1):=by
     have n:(0:Q)<=mZ-DZ-2:=(by linarith);have y:(0:Q)<2*mZ-DZ-2:=(by linarith);have h3:(0:Q)<=qZ-1:=(by linarith);simp only[e,u32];positivity
    suffices hAB:e*(qZ-1)*(2*(mZ-1)-qZ)^2<=f*qZ*((mZ-1)+1-qZ)^2 by
     rw[sub_nonneg,div_le_div_iff₀ (mul_pos h0 hf) (mul_pos he z)];have n:e*(qZ-1)*((2*mpZ-qZ)*(2*(mZ-1)-qZ))*((mZ-1)+1-qZ)<=e*(qZ-1)*(2*(mZ-1)-qZ)^2*(mpZ+1-qZ):=by
      have:=mul_le_mul_of_nonneg_left hi (mul_nonneg hp z.le)
      linarith
     have y:e*(qZ-1)*(2*(mZ-1)-qZ)^2*(mpZ+1-qZ)<=f*qZ*((mZ-1)+1-qZ)^2*(mpZ+1-qZ):=mul_le_mul_of_nonneg_right hAB h0.le;nlinarith
    set i:ℤ:=((m-2 - D:ℕ):ℤ);set g:ℤ:=((D-(q2+2):ℕ):ℤ);set d:ℤ:=(q2:ℤ);have h7:=Up i g d (by positivity) (by positivity) (by positivity)
    have k:(0:Q)<=(((((g+(d+2))+3)*((i+(g+(d+2))+2)*(d+2)+(i+(g+(d+2))+2)+(g+(d+2)))*((d+2)+2)*((g+(d+2))+2)*(2*(i+(g+(d+2))+2)-(g+(d+2))-1)*(2*(i+(g+(d+2))+2)-(g+(d+2))-2)*((i+(g+(d+2))+2)-(d+2))^2 -
     ((d+2)+1)*((i+(g+(d+2))+2)*(g+(d+2))+(i+(g+(d+2))+2)+2*(g+(d+2)))*(i+1)*((g+(d+2))+4)*i*((d+2)-1)*
     (2*(i+(g+(d+2))+2)-2 - (d+2))^2):ℤ):Q):=by
     exact_mod_cast h7
    have hj:qZ=(d:Q)+2:=by simp only[qZ,d];push_cast;ring
    have l:DZ=(g:Q)+((d:Q)+2):=by
     simp only[DZ,g,d];(try dsimp[G]);exact_mod_cast (show (D:ℤ)=(D-(q2+2):ℕ)+(q2+2) by omega)
    have u:mZ=(i:Q)+((g:Q)+((d:Q)+2))+2:=by
     have n:(m:ℤ)=i+(D:ℤ)+2:=by simp only[i];omega
     have y:mZ=(i:Q)+DZ+2:=by simp only[mZ,DZ];exact_mod_cast n
     rw[y,l]
    have r:(0:Q)<(qZ+1)*(mZ*DZ+mZ+2*DZ)*(DZ+3)^2*(mZ-DZ-1)*(2*mZ-DZ-2):=by
     have n:(0:Q)< mZ-DZ-1:=(by linarith);have y:(0:Q)<2*mZ-DZ-2:=(by linarith);have h3:(0:Q)< mZ:=(by linarith);positivity
    have h8:(0:Q)< qZ:=by linarith
    suffices hmul:0<=(f*qZ*((mZ-1)+1-qZ)^2 -
     e*(qZ-1)*(2*(mZ-1)-qZ)^2)*
     ((qZ+1)*(mZ*DZ+mZ+2*DZ)*(DZ+3)^2*(mZ-DZ-1)*(2*mZ-DZ-2)) by
     have hk:=nonneg_of_mul_nonneg_left hmul r;linarith
    have j:∀ (a1 b1 a2 b2 c1 c2 c3 c4 c5 x1 x2 y1 y2:Q),c1 ≠ 0->c2 ≠ 0->c3 ≠ 0->c4 ≠ 0->c5 ≠ 0->(a1/(c1*c2)*(b1/(c3*c4))*x1*x2-a2/c3*(b2/(c3*c5))*y1*y2)*(c1*c2*c3^2*c4*c5)=a1*b1*(x1*x2)*(c3*c5)-a2*b2*(y1*y2)*(c1*c2*c4):=by
     intros;field_simp
    have n:qZ+1 ≠ 0:=(by linarith);have y:mZ*DZ+mZ+2*DZ ≠ 0:=by
     have:(0:Q)< mZ:=by linarith
     positivity
    have h3:DZ+3 ≠ 0:=(by positivity);have h4:mZ-DZ-1 ≠ 0:=(by linarith);have h5:2*mZ-DZ-2 ≠ 0:=(by linarith);have v:=j
     ((mZ*qZ+mZ+DZ)*(qZ+2)) ((DZ+2)*(2*mZ-DZ-1))
     qZ ((DZ+4)*(mZ-DZ-2))
     (qZ+1) (mZ*DZ+mZ+2*DZ) (DZ+3) (mZ-DZ-1) (2*mZ-DZ-2)
     qZ (((mZ-1)+1-qZ)^2) (qZ-1) ((2*(mZ-1)-qZ)^2)
     n y h3 h4 h5
    dsimp only[f,e,u12,u32];rw[v];have h9:((mZ*qZ+mZ+DZ)*(qZ+2))*((DZ+2)*(2*mZ-DZ-1))*(qZ*((mZ-1)+1-qZ)^2)*((DZ+3)*(2*mZ-DZ-2)) -
     qZ*((DZ+4)*(mZ-DZ-2))*((qZ-1)*(2*(mZ-1)-qZ)^2)*((qZ+1)*(mZ*DZ+mZ+2*DZ)*(mZ-DZ-1))=
     qZ*((DZ+3)*(mZ*qZ+mZ+DZ)*(qZ+2)*(DZ+2)*(2*mZ-DZ-1)*(2*mZ-DZ-2)*(mZ-qZ)^2 -
     (qZ+1)*(mZ*DZ+mZ+2*DZ)*(mZ-DZ-1)*(DZ+4)*(mZ-DZ-2)*(qZ-1)*(2*mZ-2 - qZ)^2):=by
     have ha:∀ (mm dd qq:Q),((mm*qq+mm+dd)*(qq+2))*((dd+2)*(2*mm-dd-1))*(qq*((mm-1)+1-qq)^2)*((dd+3)*(2*mm-dd-2)) -
      qq*((dd+4)*(mm-dd-2))*((qq-1)*(2*(mm-1)-qq)^2)*((qq+1)*(mm*dd+mm+2*dd)*(mm-dd-1))=
      qq*((dd+3)*(mm*qq+mm+dd)*(qq+2)*(dd+2)*(2*mm-dd-1)*(2*mm-dd-2)*(mm-qq)^2 -
      (qq+1)*(mm*dd+mm+2*dd)*(mm-dd-1)*(dd+4)*(mm-dd-2)*(qq-1)*(2*mm-2 - qq)^2):=fun _ _ _=> by ring
     exact ha mZ DZ qZ
    rw[h9];apply mul_nonneg h8.le;have hr:mZ-DZ-1=(i:Q)+1:=by rw[u,l];ring
    have hs:mZ-DZ-2=(i:Q):=by rw[u,l];ring
    rw[hr,hs,hj,u,l];simp only[Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_one]at k;exact k
lemma Yx (m D p q:ℕ)(b:D+2<=m)(a:p+q=D) :
 let mZ:Q:=m;let DZ:Q:=D
 let u12:Q:=(DZ+2)*(2*mZ-DZ-1)/((DZ+3)*(mZ-DZ-1))
 let u32:Q:=(DZ+4)*(mZ-DZ-2)/((DZ+3)*(2*mZ-DZ-2))
 let h_fn:=fun (r:ℕ) (x:Q)=> (mZ*(r:Q)+mZ+DZ)*((r:Q)+2)*(x-(r:Q)) /
  (((r:Q)+1)*(2*x-(r:Q))*(mZ*DZ+mZ+2*DZ))*u12+
  (if 1<=r then (r:Q)*(2*x+1-(r:Q))/((x+1-(r:Q))*(DZ+3))*u32 else 0)
 (2:Q)<=h_fn p (mZ-1)+h_fn q (mZ-1):=by
 intro mZ DZ u12 u32 h_fn
 rcases Nat.eq_zero_or_pos D with hD0 | hDpos
 . have hp:p=0:=(by omega);have hq:q=0:=(by omega);simp only[h_fn,hp,hq,hD0,DZ,u12,u32,Nat.cast_zero,show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero,sub_zero,mul_zero,zero_add];have hr:(0:Q)< mZ-1:=by
    have:(1:Q)< mZ:=by simp only[mZ];exact_mod_cast (show 1< m by omega)
    linarith
   have hs:(0:Q)< mZ:=(by linarith);have u:(mZ*2*(mZ-1)/(1*(2*(mZ-1))*mZ))*(2*(2*mZ-1)/(3*(mZ-1)))=2*(2*mZ-1)/(3*(mZ-1)):=by
    have:mZ-1 ≠ 0:=hr.ne';have:mZ ≠ 0:=hs.ne';field_simp
   rw[u]
   have:(2:Q)<=2*(2*(2*mZ-1))/(3*(mZ-1)):=by
    rw[le_div_iff₀ (by linarith)];nlinarith
   linarith [show 2*(2*(2*mZ-1)/(3*(mZ-1)))=2*(2*(2*mZ-1))/(3*(mZ-1)) by ring]
 ·
  set g:ℤ:=((m-2 - D:ℕ):ℤ);set e:ℤ:=(p:ℤ);set f:ℤ:=(q:ℤ);have y:=X5 g e f (by positivity) (by positivity) (by positivity) (by omega);let D':ℤ:=e+f;let m':ℤ:=g+D'+2;let v:ℤ:=(D'+3)^2*(m'*D'+m'+2*D')*(g+1)*(2*m'-D'-2);let w:ℤ:=(e+1)*(f+1)*(2*m'-2 - e)*(2*m'-2 - f)*(m'-e)*(m'-f);let hc:ℤ:=(m'*e+m'+D')*(e+2)*(m'-1 - e)*(D'+2)*(2*m'-D'-1)*((D'+3)*(2*m'-D'-2)*(f+1)*(2*m'-2 - f)*(m'-e)*(m'-f));let hd:ℤ:=(m'*f+m'+D')*(f+2)*(m'-1 - f)*(D'+2)*(2*m'-D'-1)*((D'+3)*(2*m'-D'-2)*(e+1)*(2*m'-2 - e)*(m'-e)*(m'-f));let he:ℤ:=e*(2*m'-1 - e)*(D'+4)*g*((m'*D'+m'+2*D')*(g+1)*(e+1)*(f+1)*(2*m'-2 - e)*(2*m'-2 - f)*(m'-f));let hf:ℤ:=f*(2*m'-1 - f)*(D'+4)*g*((m'*D'+m'+2*D')*(g+1)*(e+1)*(f+1)*(2*m'-2 - e)*(2*m'-2 - f)*(m'-e));have i:(0:Q)<=((hc+hd+he+hf-2*v*w:ℤ):Q):=by
   exact_mod_cast y
  have z:(if 1<=p then (p:Q)*(2*(mZ-1)+1-(p:Q))/((mZ-1+1-(p:Q))*(DZ+3))*u32 else 0)=(p:Q)*(2*(mZ-1)+1-(p:Q))/((mZ-1+1-(p:Q))*(DZ+3))*u32:=by
   split_ifs with u;· rfl
   . have:p=0:=by omega
     subst this;simp
  have h0:(if 1<=q then (q:Q)*(2*(mZ-1)+1-(q:Q))/((mZ-1+1-(q:Q))*(DZ+3))*u32 else 0)=(q:Q)*(2*(mZ-1)+1-(q:Q))/((mZ-1+1-(q:Q))*(DZ+3))*u32:=by
   split_ifs with u;· rfl
   . have:q=0:=by omega
     subst this;simp
  simp only[h_fn,z,h0];have n:DZ=(e:Q)+(f:Q):=by simp only[DZ,e,f];exact_mod_cast a.symm
  have h:mZ=(g:Q)+((e:Q)+(f:Q))+2:=by
   have:(m:ℤ)=g+(D:ℤ)+2:=by simp only[g];omega
   have:mZ=(g:Q)+DZ+2:=by simp only[mZ,DZ];exact_mod_cast this
   rw[this,n]
  have k:(0:Q)<(DZ+3)^2*(mZ*DZ+mZ+2*DZ)*((g:Q)+1)*(2*mZ-DZ-2):=by
   have:(0:Q)< mZ:=by rw[h];positivity
   have:(0:Q)<2*mZ-DZ-2:=by rw[h,n];linarith [show (0:Q)<=g by positivity,show (0:Q)<=e by positivity,show (0:Q)<=f by positivity]
   positivity
  have l:(0:Q)<((p:Q)+1)*((q:Q)+1)*(2*mZ-2 - (p:Q))*(2*mZ-2 - (q:Q))*(mZ-(p:Q))*(mZ-(q:Q)):=by
   have ho:(0:Q)<=(g:Q):=by simp only[g];positivity
   have u:(0:Q)<2*mZ-2 - (p:Q):=by rw[h];simp only[e,f,Int.cast_natCast];linarith [show (0:Q)<=(p:Q) by positivity,show (0:Q)<=(q:Q) by positivity]
   have h2:(0:Q)<2*mZ-2 - (q:Q):=by rw[h];simp only[e,f,Int.cast_natCast];linarith [show (0:Q)<=(p:Q) by positivity,show (0:Q)<=(q:Q) by positivity]
   have h3:(0:Q)< mZ-(p:Q):=by rw[h];simp only[e,f,Int.cast_natCast];linarith [show (0:Q)<=(q:Q) by positivity]
   have h4:(0:Q)< mZ-(q:Q):=by rw[h];simp only[e,f,Int.cast_natCast];linarith [show (0:Q)<=(p:Q) by positivity]
   positivity
  suffices hclear:0<=((((mZ*(p:Q)+mZ+DZ)*((p:Q)+2)*(mZ-1 - (p:Q)) /
   (((p:Q)+1)*(2*(mZ-1)-(p:Q))*(mZ*DZ+mZ+2*DZ))*u12+
   (p:Q)*(2*(mZ-1)+1-(p:Q))/((mZ-1+1-(p:Q))*(DZ+3))*u32)+
   ((mZ*(q:Q)+mZ+DZ)*((q:Q)+2)*(mZ-1 - (q:Q)) /
    (((q:Q)+1)*(2*(mZ-1)-(q:Q))*(mZ*DZ+mZ+2*DZ))*u12+
    (q:Q)*(2*(mZ-1)+1-(q:Q))/((mZ-1+1-(q:Q))*(DZ+3))*u32))-2)*
   (((DZ+3)^2*(mZ*DZ+mZ+2*DZ)*((g:Q)+1)*(2*mZ-DZ-2))*(((p:Q)+1)*((q:Q)+1)*(2*mZ-2 - (p:Q))*(2*mZ-2 - (q:Q))*(mZ-(p:Q))*(mZ-(q:Q)))) by
   have:=nonneg_of_mul_nonneg_left hclear (mul_pos k l);linarith
  have j:∀ (ss pp qq:Q),
   let d:=pp+qq;let c:=ss+d+2
   pp+1 ≠ 0->qq+1 ≠ 0->d+3 ≠ 0->c*d+c+2*d ≠ 0->
   ss+1 ≠ 0->2*c-d-2 ≠ 0->2*c-2 - pp ≠ 0->2*c-2 - qq ≠ 0->
   c-pp ≠ 0->c-qq ≠ 0->
   (((c*pp+c+d)*(pp+2)*(c-1 - pp) /
    ((pp+1)*(2*(c-1)-pp)*(c*d+c+2*d))*
    ((d+2)*(2*c-d-1)/((d+3)*(c-d-1)))+
    pp*(2*(c-1)+1-pp)/((c-1+1-pp)*(d+3))*((d+4)*(c-d-2)/((d+3)*(2*c-d-2))))+
    ((c*qq+c+d)*(qq+2)*(c-1 - qq) /
     ((qq+1)*(2*(c-1)-qq)*(c*d+c+2*d))*
     ((d+2)*(2*c-d-1)/((d+3)*(c-d-1)))+
     qq*(2*(c-1)+1-qq)/((c-1+1-qq)*(d+3))*((d+4)*(c-d-2)/((d+3)*(2*c-d-2))))-2)*
   (((d+3)^2*(c*d+c+2*d)*(ss+1)*(2*c-d-2))*((pp+1)*(qq+1)*(2*c-2 - pp)*(2*c-2 - qq)*(c-pp)*(c-qq)))=
   (c*pp+c+d)*(pp+2)*(c-1 - pp)*(d+2)*(2*c-d-1)*((d+3)*(2*c-d-2)*(qq+1)*(2*c-2 - qq)*(c-pp)*(c-qq))+
   (c*qq+c+d)*(qq+2)*(c-1 - qq)*(d+2)*(2*c-d-1)*((d+3)*(2*c-d-2)*(pp+1)*(2*c-2 - pp)*(c-pp)*(c-qq))+
   pp*(2*c-1 - pp)*(d+4)*ss*((c*d+c+2*d)*(ss+1)*(pp+1)*(qq+1)*(2*c-2 - pp)*(2*c-2 - qq)*(c-qq))+
   qq*(2*c-1 - qq)*(d+4)*ss*((c*d+c+2*d)*(ss+1)*(pp+1)*(qq+1)*(2*c-2 - pp)*(2*c-2 - qq)*(c-pp)) -
   2*((d+3)^2*(c*d+c+2*d)*(ss+1)*(2*c-d-2))*((pp+1)*(qq+1)*(2*c-2 - pp)*(2*c-2 - qq)*(c-pp)*(c-qq)):=by
   intro ss pp qq d c u h2 h3 h4 h5 h6 h7 h8 h9 hb;have hg:c-d-1=ss+1:=by simp only[c];ring
   have hh:c-d-2=ss:=by simp only[c];ring
   have hi:2*(c-1)-pp=2*c-2 - pp:=(by ring);have hj:2*(c-1)-qq=2*c-2 - qq:=(by ring);have hk:c-1+1-pp=c-pp:=(by ring);have hl:c-1+1-qq=c-qq:=(by ring);have hm:2*(c-1)+1-pp=2*c-1 - pp:=(by ring);have hn:2*(c-1)+1-qq=2*c-1 - qq:=(by ring);rw[hg,hh,hi,hj,hk,hl,hm,hn];have s:∀ (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10:Q),c1 ≠ 0->c2 ≠ 0->c3 ≠ 0->c4 ≠ 0->c5 ≠ 0->c6 ≠ 0->c7 ≠ 0->c8 ≠ 0->c9 ≠ 0->c10 ≠ 0->((a1/(c1*c7*c4)*(b1/(c3*c5))+a2/(c9*c3)*(b2/(c3*c6)))+(a3/(c2*c8*c4)*(b3/(c3*c5))+a4/(c10*c3)*(b4/(c3*c6)))-2)*((c3^2*c4*c5*c6)*(c1*c2*c7*c8*c9*c10))=a1*b1*(c3*c6*c2*c8*c9*c10)+a3*b3*(c3*c6*c1*c7*c9*c10)+a2*b2*(c4*c5*c1*c2*c7*c8*c10)+a4*b4*(c4*c5*c1*c2*c7*c8*c9) -
    2*(c3^2*c4*c5*c6)*(c1*c2*c7*c8*c9*c10):=by
    intros;field_simp;ring
   have ha:=s
    ((c*pp+c+d)*(pp+2)*(c-1 - pp))
    (pp*(2*c-1 - pp))
    ((c*qq+c+d)*(qq+2)*(c-1 - qq))
    (qq*(2*c-1 - qq))
    ((d+2)*(2*c-d-1))
    ((d+4)*ss)
    ((d+2)*(2*c-d-1))
    ((d+4)*ss)
    (pp+1) (qq+1) (d+3) (c*d+c+2*d) (ss+1) (2*c-d-2)
    (2*c-2 - pp) (2*c-2 - qq) (c-pp) (c-qq)
    u h2 h3 h4 h5 h6 h7 h8 h9 hb
   simpa only[mul_assoc] using ha
  have u:(p:Q)+1 ≠ 0:=(by positivity);have h2:(q:Q)+1 ≠ 0:=(by positivity);have h3:(p:Q)+(q:Q)+3 ≠ 0:=(by positivity);have ht:(0:Q)<=(g:Q):=by simp only[g];positivity
  have h4:((g:Q)+((p:Q)+(q:Q))+2)*((p:Q)+(q:Q))+((g:Q)+((p:Q)+(q:Q))+2)+2*((p:Q)+(q:Q)) ≠ 0:=(by positivity);have h5:(g:Q)+1 ≠ 0:=(by linarith);have h6:2*((g:Q)+((p:Q)+(q:Q))+2)-((p:Q)+(q:Q))-2 ≠ 0:=(by linarith);have h7:2*((g:Q)+((p:Q)+(q:Q))+2)-2 - (p:Q) ≠ 0:=(by linarith);have h8:2*((g:Q)+((p:Q)+(q:Q))+2)-2 - (q:Q) ≠ 0:=(by linarith);have h9:((g:Q)+((p:Q)+(q:Q))+2)-(p:Q) ≠ 0:=(by linarith);have hb:((g:Q)+((p:Q)+(q:Q))+2)-(q:Q) ≠ 0:=(by linarith);have t:=j (g:Q) (p:Q) (q:Q) u h2 h3 h4 h5 h6 h7 h8 h9 hb;simp only[u12,u32];rw[h,n];simp only[e,f,Int.cast_natCast];rw[t];simp only[hc,hd,he,hf,v,w,m',D',e,f]at i;simp only[Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_one,Int.cast_natCast]at i;exact i
lemma He (m mp D p q:ℕ)(a:D+2<=m)(b:m-1<=mp)(c:p+q=D) :
 let mZ:Q:=m;let mpZ:Q:=mp;let DZ:Q:=D
 let u12:Q:=(DZ+2)*(2*mZ-DZ-1)/((DZ+3)*(mZ-DZ-1))
 let u32:Q:=(DZ+4)*(mZ-DZ-2)/((DZ+3)*(2*mZ-DZ-2))
 let h_fn:=fun (r:ℕ) (x:Q)=> (mZ*(r:Q)+mZ+DZ)*((r:Q)+2)*(x-(r:Q)) /
  (((r:Q)+1)*(2*x-(r:Q))*(mZ*DZ+mZ+2*DZ))*u12+
  (if 1<=r then (r:Q)*(2*x+1-(r:Q))/((x+1-(r:Q))*(DZ+3))*u32 else 0)
 (2:Q)<=h_fn p mZ+h_fn q mpZ:=by
 intro mZ mpZ DZ u12 u32 h_fn;have d:h_fn p (mZ-1)<=h_fn p mZ:=Rj (m:=m) (mp:=m) (D:=D) (q:=p) a (by omega) (by omega);have e:h_fn q (mZ-1)<=h_fn q mpZ:=Rj (m:=m) (mp:=mp) (D:=D) (q:=q) a (by omega) b;have f:(2:Q)<=h_fn p (mZ-1)+h_fn q (mZ-1):=Yx m D p q a c;linarith
lemma Yy (m mp D:ℕ)(g:D+2<=m)(i:m-1<=mp) :
 let u:ℕ->ℤ:=fun r=> if r<=m then F (m+3) (m-r) else 0
 let w:ℕ->ℤ:=fun r=> if r<=mp then F (mp+3) (mp-r) else 0
 2*(∑ p∈range (D+1),u p*w (D-p))*u (D+2)<=(∑ p∈range (D+2),u p*w (D+1-p))*u (D+1)+(if 1<=D then ∑ r∈range D,u r*w (D-1 - r) else 0)*u (D+3):=by
 intro u w;have hc:∀ r,0<=u r:=fun r=> by simp only[u];split_ifs<;> [exact Gd _ _;rfl]
 have hk:∀ r,0<=w r:=fun r=> by simp only[w];split_ifs<;> [exact Gd _ _;rfl]
 have g1:=Ke u w hc hk m D;have hl:=Kf u w hc hk D;have hm:(∑ p∈range (D+1),G (m*p+m+D)*(u (p+1):Q)*(w (D-p):Q)+∑ p∈range (D+1),G (m*(D-p)+m+D)*(u p:Q)*(w (D-p+1):Q)) /
  G (m*D+m+2*D)<=
  (∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q)):=by
  rw[div_le_iff₀ (by (try dsimp[G]);exact_mod_cast (show 0< m*D+m+2*D by omega))];have hup':∑ p∈range (D+1),G (m*p+m+D)*(u (p+1):Q)*(w (D-p):Q)+∑ p∈range (D+1),G (m*(D-p)+m+D)*(u p:Q)*(w (D-p+1):Q)<=G (m*D+m+2*D)*∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q):=by (try dsimp[G]);exact_mod_cast g1
  linarith
 have hn:(∑ p∈range (D+1),(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)+∑ p∈range (D+1),(if 1<=D-p then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)) /
  G (D+3)<=
  (if 1<=D then ∑ r∈range D,(u r:Q)*(w (D-1 - r):Q) else 0):=by
  rw[div_le_iff₀ (by (try dsimp[G]);exact_mod_cast (show 0< D+3 by omega))];have hdn':(∑ p∈range (D+1),(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)+∑ p∈range (D+1),(if 1<=D-p then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0))<=G (D+3)*(if 1<=D then ∑ r∈range D,(u r:Q)*(w (D-1 - r):Q) else 0):=by
   split_ifs at hl ⊢<;> ((try dsimp[G]);exact_mod_cast hl)
  linarith
 suffices hmainQ:2*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))*(u (D+2):Q)<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(u (D+1):Q)+(if 1<=D then ∑ r∈range D,(u r:Q)*(w (D-1 - r):Q) else 0)*(u (D+3):Q) by
  have:((2*(∑ p∈range (D+1),u p*w (D-p))*u (D+2):ℤ):Q)<=(((∑ p∈range (D+2),u p*w (D+1-p))*u (D+1)+(if 1<=D then ∑ r∈range D,u r*w (D-1 - r) else 0)*u (D+3):ℤ):Q):=by
   split_ifs at hmainQ ⊢<;> simpa using hmainQ
  exact_mod_cast this
 have ho:(0:Q)<=(u (D+1):Q):=(by exact_mod_cast hc (D+1));have hq:(0:Q)<=(u (D+3):Q):=(by exact_mod_cast hc (D+3));have hf:=add_le_add (mul_le_mul_of_nonneg_right hm ho) (mul_le_mul_of_nonneg_right hn hq);refine le_trans ?_ hf;have hs:2*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))*(u (D+2):Q)=∑ p∈range (D+1),2*((u p:Q)*(w (D-p):Q)*(u (D+2):Q)):=by
  rw[mul_sum,sum_mul];apply sum_congr rfl;intro p _;ring
 have ht:((∑ p∈range (D+1),G (m*p+m+D)*(u (p+1):Q)*(w (D-p):Q)+∑ p∈range (D+1),G (m*(D-p)+m+D)*(u p:Q)*(w (D-p+1):Q)) /
  G (m*D+m+2*D))*(u (D+1):Q)+
  ((∑ p∈range (D+1),(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)+∑ p∈range (D+1),(if 1<=D-p then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)) /
   G (D+3))*(u (D+3):Q)=
  ∑ p∈range (D+1),((G (m*p+m+D)*(u (p+1):Q)*(w (D-p):Q)+G (m*(D-p)+m+D)*(u p:Q)*(w (D-p+1):Q)) /
   G (m*D+m+2*D)*(u (D+1):Q)+
   ((if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)+(if 1<=D-p then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)) /
    G (D+3)*(u (D+3):Q)):=by
  rw[<- sum_add_distrib,<- sum_add_distrib,sum_div,sum_div,sum_mul,sum_mul,<- sum_add_distrib]
 rw[hs,ht];apply sum_le_sum;intro p hp;rw[mem_range]at hp;set q:=D-p;have g2:p+q=D:=(by omega);have hu:(0:Q)<(u p:Q):=by
  simp only[u,show p<=m by omega,↓reduceIte];exact_mod_cast Ky (by omega) (by omega)
 have hv:(0:Q)<(w q:Q):=by
  simp only[w,show q<=mp by omega,↓reduceIte];exact_mod_cast Ky (by omega) (by omega)
 have hw:(0:Q)<(u (D+2):Q):=by
  simp only[u,show D+2<=m by omega,↓reduceIte];exact_mod_cast Ky (by omega) (by omega)
 have s:∀ r< m,(u (r+1):Q)=(G (r+2)*G (m-r)/(G (r+1)*G (2*m-r)))*(u r:Q):=by
  intro r hr;have h:=I5 m r hr;have h2:m-r - 1=m-(r+1):=(by omega);rw[h2]at h;have hQ:(G (r+1)*G (2*m-r))*(F (m+3) (m-(r+1)):Q)=(G (r+2)*G (m-r))*(F (m+3) (m-r):Q):=by (try dsimp[G]);exact_mod_cast h
  simp only[u,show r+1<=m by omega,show r<=m by omega,↓reduceIte];have n:(G (r+1)*G (2*m-r)) ≠ 0:=by
   (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:r+1 ≠ 0) (by omega:2*m-r ≠ 0)
  rw[div_mul_eq_mul_div,eq_div_iff n,mul_comm];exact hQ
 have h7:∀ r< mp,(w (r+1):Q)=(G (r+2)*G (mp-r)/(G (r+1)*G (2*mp-r)))*(w r:Q):=by
  intro r hr;have h:=I5 mp r hr;have h2:mp-r - 1=mp-(r+1):=(by omega);rw[h2]at h;have hQ:(G (r+1)*G (2*mp-r))*(F (mp+3) (mp-(r+1)):Q)=(G (r+2)*G (mp-r))*(F (mp+3) (mp-r):Q):=by (try dsimp[G]);exact_mod_cast h
  simp only[w,show r+1<=mp by omega,show r<=mp by omega,↓reduceIte];have n:(G (r+1)*G (2*mp-r)) ≠ 0:=by
   (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:r+1 ≠ 0) (by omega:2*mp-r ≠ 0)
  rw[div_mul_eq_mul_div,eq_div_iff n,mul_comm];exact hQ
 have t:∀ r,1<=r->r<=m->(u (r-1):Q)=(G (r)*G (2*m+1-r)/(G (r+1)*G (m+1-r)))*(u r:Q):=by
  intro r hr1 hr2;have h:=I5 m (r-1) (by omega);have h2:m-(r-1)-1=m-r:=(by omega);have h3:r-1+1=r:=(by omega);have h4:r-1+2=r+1:=(by omega);have h5:2*m-(r-1)=2*m+1-r:=(by omega);have h6:m-(r-1)=m+1-r:=(by omega);rw[h2,h3,h4,h5]at h;have hQ:(G (r)*G (2*m+1-r))*(F (m+3) (m-r):Q)=(G (r+1)*G (m+1-r))*(F (m+3) (m-(r-1)):Q):=by
   rw[<- h6];(try dsimp[G]);exact_mod_cast h
  simp only[u,show r-1<=m by omega,hr2,↓reduceIte];have n:(G (r+1)*G (m+1-r)) ≠ 0:=by
   (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:r+1 ≠ 0) (by omega:m+1-r ≠ 0)
  rw[div_mul_eq_mul_div,eq_div_iff n,mul_comm];exact hQ.symm
 have h8:∀ r,1<=r->r<=mp->(w (r-1):Q)=(G (r)*G (2*mp+1-r)/(G (r+1)*G (mp+1-r)))*(w r:Q):=by
  intro r hr1 hr2;have h:=I5 mp (r-1) (by omega);have h2:mp-(r-1)-1=mp-r:=(by omega);have h3:r-1+1=r:=(by omega);have h4:r-1+2=r+1:=(by omega);have h5:2*mp-(r-1)=2*mp+1-r:=(by omega);have h6:mp-(r-1)=mp+1-r:=(by omega);rw[h2,h3,h4,h5]at h;have hQ:(G (r)*G (2*mp+1-r))*(F (mp+3) (mp-r):Q)=(G (r+1)*G (mp+1-r))*(F (mp+3) (mp-(r-1)):Q):=by
   rw[<- h6];(try dsimp[G]);exact_mod_cast h
  simp only[w,show r-1<=mp by omega,hr2,↓reduceIte];have n:(G (r+1)*G (mp+1-r)) ≠ 0:=by
   (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:r+1 ≠ 0) (by omega:mp+1-r ≠ 0)
  rw[div_mul_eq_mul_div,eq_div_iff n,mul_comm];exact hQ.symm
 have hx:(u (D+1):Q)=(G (D+2)*G (2*m-D - 1)/(G (D+3)*G (m-D - 1)))*(u (D+2):Q):=by
  have h:=t (D+2) (by omega) (by omega);have e1:D+2-1=D+1:=(by omega);have e2:D+2+1=D+3:=(by omega);have e3:2*m+1-(D+2)=2*m-D - 1:=(by omega);have e4:m+1-(D+2)=m-D - 1:=(by omega);rw[e1,e2,e3,e4]at h;exact h
 have hy:(u (D+3):Q)=(G (D+4)*G (m-D - 2)/(G (D+3)*G (2*m-D - 2)))*(u (D+2):Q):=by
  by_cases hD3:D+2< m
  . have h:=s (D+2) hD3;have e1:D+2+1=D+3:=(by omega);have e2:D+2+2=D+4:=(by omega);have e3:m-(D+2)=m-D - 2:=(by omega);have e4:2*m-(D+2)=2*m-D - 2:=(by omega);rw[e1,e2,e3,e4]at h;exact h
  . have hg:m-D - 2=0:=(by omega);have hu0':u (D+3)=0:=(by simp[u,show ¬ D+3<=m by omega]);rw[hg,hu0'];simp
 set j:Q:=(m:Q);set k:Q:=(mp:Q);set l:Q:=(D:Q);set hd:Q:=(l+2)*(2*j-l-1)/((l+3)*(j-l-1));set he:Q:=(l+4)*(j-l-2)/((l+3)*(2*j-l-2));let h9 (r:ℕ) (x:Q):Q:=(j*(r:Q)+j+l)*((r:Q)+2)*(x-(r:Q)) /
  (((r:Q)+1)*(2*x-(r:Q))*(j*l+j+2*l))*hd+
  (if 1<=r then (r:Q)*(2*x+1-(r:Q))/((x+1-(r:Q))*(l+3))*he else 0)
 have z :
  ((G (m*p+m+D)*(u (p+1):Q)*(w q:Q)+G (m*q+m+D)*(u p:Q)*(w (q+1):Q)) /
   G (m*D+m+2*D)*(u (D+1):Q)+
   ((if 1<=p then (G (p+1))*(u (p-1):Q)*(w q:Q) else 0)+(if 1<=q then (G (q+1))*(u p:Q)*(w (q-1):Q) else 0)) /
    G (D+3)*(u (D+3):Q))=
  (h9 p j+h9 q k)*((u p:Q)*(w q:Q)*(u (D+2):Q)):=by
  rw[s p (by omega),h7 q (by omega),hx,hy]
  have ha:(G (D+2)*G (2*m-D - 1) /
   (G (D+3)*G (m-D - 1)))=hd:=by
   simp only[hd,j,l];have e1:G (2*m-D - 1)=2*(m:Q)-(D:Q)-1:=by
    (try dsimp[G]);exact_mod_cast (show ((2*m-D - 1:ℕ):ℤ)=2*(m:ℤ)-(D:ℤ)-1 by omega)
   have e2:G (m-D - 1)=(m:Q)-(D:Q)-1:=by
    (try dsimp[G]);exact_mod_cast (show ((m-D - 1:ℕ):ℤ)=(m:ℤ)-(D:ℤ)-1 by omega)
   rw[e1,e2];push_cast;ring
  have hb:(G (D+4)*G (m-D - 2) /
   (G (D+3)*G (2*m-D - 2)))=he:=by
   simp only[he,j,l];have e1:G (m-D - 2)=(m:Q)-(D:Q)-2:=by
    (try dsimp[G]);exact_mod_cast (show ((m-D - 2:ℕ):ℤ)=(m:ℤ)-(D:ℤ)-2 by omega)
   have e2:G (2*m-D - 2)=2*(m:Q)-(D:Q)-2:=by
    (try dsimp[G]);exact_mod_cast (show ((2*m-D - 2:ℕ):ℤ)=2*(m:ℤ)-(D:ℤ)-2 by omega)
   rw[e1,e2];push_cast;ring
  rw[ha,hb];have v:∀ r ≤ m,G (m-r)=j-(r:Q)/\G (2*m-r)=2*j-(r:Q):=fun r hr=> by
   dsimp[G];simp only[j];constructor<;> [exact_mod_cast (show ((m-r:ℕ):ℤ)=m-r by omega);
    exact_mod_cast (show ((2*m-r:ℕ):ℤ)=2*m-r by omega)]
  have y:∀ r ≤ mp,G (mp-r)=k-(r:Q)/\G (2*mp-r)=2*k-(r:Q):=fun r hr=> by
   dsimp[G];simp only[k];constructor<;> [exact_mod_cast (show ((mp-r:ℕ):ℤ)=mp-r by omega);
    exact_mod_cast (show ((2*mp-r:ℕ):ℤ)=2*mp-r by omega)]
  rw[(v p (by omega)).1,(v p (by omega)).2,(y q (by omega)).1,(y q (by omega)).2];have hh:(if 1<=p then (G (p+1))*(u (p-1):Q)*(w q:Q) else 0)=(if 1<=p then (p:Q)*(2*j+1-(p:Q))/(j+1-(p:Q)) else 0)*((u p:Q)*(w q:Q)):=by
   split_ifs with h1
   . rw[t p h1 (by omega)];have e1:G (2*m+1-p)=2*j+1-(p:Q):=by
      simp only[j];(try dsimp[G]);exact_mod_cast (show ((2*m+1-p:ℕ):ℤ)=2*m+1-p by omega)
     have e2:G (m+1-p)=j+1-(p:Q):=by
      simp only[j];(try dsimp[G]);exact_mod_cast (show ((m+1-p:ℕ):ℤ)=m+1-p by omega)
     rw[e1,e2];have g3:G (p+1) ≠ 0:=(by positivity);have g4:j+1-(p:Q) ≠ 0:=by
      have:(p:Q)<=j:=by simp only[j];exact_mod_cast (show p<=m by omega)
      linarith
     field_simp
   . simp
  have hi:(if 1<=q then (G (q+1))*(u p:Q)*(w (q-1):Q) else 0)=(if 1<=q then (q:Q)*(2*k+1-(q:Q))/(k+1-(q:Q)) else 0)*((u p:Q)*(w q:Q)):=by
   split_ifs with h1
   . rw[h8 q h1 (by omega)];have e1:G (2*mp+1-q)=2*k+1-(q:Q):=by
      simp only[k];(try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=2*mp+1-q by omega)
     have e2:G (mp+1-q)=k+1-(q:Q):=by
      simp only[k];(try dsimp[G]);exact_mod_cast (show ((mp+1-q:ℕ):ℤ)=mp+1-q by omega)
     rw[e1,e2];have g5:G (q+1) ≠ 0:=(by positivity);have g0:k+1-(q:Q) ≠ 0:=by
      have:(q:Q)<=k:=by simp only[k];exact_mod_cast (show q<=mp by omega)
      linarith
     field_simp
   . simp
  rw[hh,hi];have g6:G (m*p+m+D)=j*(p:Q)+j+l:=by simp only[j,l];push_cast;ring
  have g7:G (m*q+m+D)=j*(q:Q)+j+l:=by simp only[j,l];push_cast;ring
  have g8:G (m*D+m+2*D)=j*l+j+2*l:=by simp only[j,l];push_cast;ring
  have g9:G (p+2)=(p:Q)+2:=by push_cast;ring
  have ga:G (p+1)=(p:Q)+1:=by push_cast;ring
  have gb:G (q+2)=(q:Q)+2:=by push_cast;ring
  have gc:G (q+1)=(q:Q)+1:=by push_cast;ring
  have gd:G (D+3)=l+3:=by simp only[l];push_cast;ring
  rw[g6,g7,g8,g9,ga,gb,gc,gd];have hz:∀ (a1 a2 b1 b2 c1 c2 d1 d2 U1 U2 X1 X2 X3:Q),((a1*(b1*X1)*X2+a2*X1*(b2*X2))/d1*(U1*X3)+(c1*(X1*X2)+c2*(X1*X2))/d2*(U2*X3))=((a1*b1/d1*U1+c1/d2*U2)+(a2*b2/d1*U1+c2/d2*U2))*(X1*X2*X3):=by intros;ring
  have hj:=hz
   (j*(p:Q)+j+l) (j*(q:Q)+j+l)
   (((p:Q)+2)*(j-(p:Q))/(((p:Q)+1)*(2*j-(p:Q))))
   (((q:Q)+2)*(k-(q:Q))/(((q:Q)+1)*(2*k-(q:Q))))
   (if 1<=p then (p:Q)*(2*j+1-(p:Q))/(j+1-(p:Q)) else 0)
   (if 1<=q then (q:Q)*(2*k+1-(q:Q))/(k+1-(q:Q)) else 0)
   (j*l+j+2*l) (l+3) hd he (u p:Q) (w q:Q) (u (D+2):Q)
  rw[hj];congr 1;dsimp only[h9];have h1:∀ (a b c d e f U:Q),a*(b*c/(d*e))/f*U=a*b*c/(d*e*f)*U:=by
   intros;ring
  have h2:∀ (P:Prop) [Decidable P] (a b c U:Q),(if P then a/b else 0)/c*U=(if P then a/(b*c)*U else 0):=by
   intro P _ a b c U;split_ifs<;> ring
  rw[h1,h1,h2,h2]
 rw[z];have h0:(0:Q)<=(u p:Q)*(w q:Q)*(u (D+2):Q):=(by positivity);exact mul_le_mul_of_nonneg_right (He m mp D p q g i g2) h0
theorem Bz {n j k:ℕ}(f:6<=n)(a:3<=j)(b:2*j<=n)(c:1<=k)(d:k<=n-5) : Δ n j (k-1)*Δ n j (k+1)<=Δ n j k^2:=by
 set v:=n-j;have he:j+3<=n:=(by omega);set A:ℕ->ℤ:=fun r=> shift (P (n-1) j) 1 r;set B:ℕ->ℤ:=fun r=> C (v-3)*shift (F j) (v-1) r;have hΔ:∀ r,Δ n j r=A r-B r:=fun r=> Δ_eq_sub he r;rw[hΔ (k-1),hΔ (k+1),hΔ k];have hq:A (k-1)*A (k+1)<=A k^2:=by
  simp only[A,shift]
  by_cases hk2':2<=k
  . simp only[show 1<=k-1 by omega,show 1<=k+1 by omega,show 1<=k by omega,↓reduceIte,show k+1-1=k-1+1 by omega];exact P_log_concave (n-1) j (k-1) (by omega)
  . have h5:k=1:=(by omega);subst h5;simp;positivity
 have hs:B (k-1)*B (k+1)<=B k^2:=by
  simp only[B,shift];have hf:0<=C (v-3)^2:=sq_nonneg _
  by_cases hv1:v<=k
  . simp only[show v-1<=k-1 by omega,show v-1<=k+1 by omega,show v-1<=k by omega,↓reduceIte];have hg:=F_log_concave a (k:=k-(v-1)) (by omega);have e1:k-1 - (v-1)=k-(v-1)-1:=(by omega);have e2:k+1-(v-1)=k-(v-1)+1:=(by omega);rw[e1,e2]
    calc C (v-3)*F j (k-(v-1)-1)*(C (v-3)*F j (k-(v-1)+1))
          =C (v-3)^2*(F j (k-(v-1)-1)*F j (k-(v-1)+1)):=by ring
     _<=C (v-3)^2*F j (k-(v-1))^2:=mul_le_mul_of_nonneg_left hg hf
     _=(C (v-3)*F j (k-(v-1)))^2:=by ring
  . have:¬ v-1<=k-1:=by omega
    simp only[this,↓reduceIte,mul_zero,zero_mul];positivity
 suffices hcross:2*A k*B k<=A (k-1)*B (k+1)+A (k+1)*B (k-1) by nlinarith
 have s:∀ r,0<=A r:=fun r=> by
  unfold A shift;split_ifs
  . exact J1 _ _ _
  . exact le_rfl
 have t:∀ r,0<=B r:=fun r=> by
  unfold B shift;split_ifs
  . exact mul_nonneg (Ie _) (Gd _ _)
  . simp
 by_cases hBk:k< v-1
 . have x:B k=0:=by
    simp only[B,shift,show ¬ v-1<=k by omega,↓reduceIte,mul_zero]
   rw[x];nlinarith [mul_nonneg (s (k-1)) (t (k+1)),mul_nonneg (s (k+1)) (t (k-1))]
 . by_cases hAk:k> n-6
   ·
    have y:A k=0:=by
     simp only[A,shift,show 1<=k by omega,↓reduceIte];exact Ix (n:=n-1) a (by omega) (by omega)
    rw[y];nlinarith [mul_nonneg (s (k-1)) (t (k+1)),mul_nonneg (s (k+1)) (t (k-1))]
   ·
    set m:=j-3;set mp:=v-4;set D:=n-6 - k;have ht:2<=m:=(by omega);have hh:m-1<=mp:=(by omega);have hk:D+2<=m:=(by omega);have ho:D+1<=mp:=(by omega);have h6:0< C (v-3):=Be _;set u:ℕ->ℤ:=fun p=> if p<=m then F j (m-p) else 0;set w:ℕ->ℤ:=fun q=> if q<=mp then F (v-1) (mp-q) else 0;have hu:∀ p,0<=u p:=fun p=> by simp only[u];split_ifs;exact Gd _ _;rfl
    have hv:∀ q,0<=w q:=fun q=> by simp only[w];split_ifs;exact Gd _ _;rfl
    have g:∀ r ≤ m+mp,P (n-1) j (m+mp-r)=∑ p∈range (r+1),u p*w (r-p):=by
     intro r hr;unfold P;have l:n-1 - j=v-1:=(by omega);rw[l];refine sum_bij_ne_zero (fun i _ _=> m-i) ?_ ?_ ?_ ?_
     . intro i hi hnz;rw[mem_range]at hi ⊢;have h9:i<=m:=by
        by_contra h;push Not at h;exact hnz (by rw[G4 a (by omega),zero_mul])
       have ha:m+mp-r - i<=mp:=by
        by_contra h;push Not at h;exact hnz (by rw[G4 (v:=v-1) (by omega) (by omega),mul_zero])
       omega
     . intro i1 h9 hnz1 i2 ha hnz2 h;have h1:i1<=m:=by
        by_contra hc;push Not at hc;exact hnz1 (by rw[G4 a (by omega),zero_mul])
       have h2:i2<=m:=by
        by_contra hc;push Not at hc;exact hnz2 (by rw[G4 a (by omega),zero_mul])
       omega
     . intro p hp hnz;rw[mem_range]at hp;have hl:p<=m:=by
        by_contra h;push Not at h;exact hnz (by simp[u,show ¬ p<=m by omega])
       have hm:r-p<=mp:=by
        by_contra h;push Not at h;exact hnz (by simp[w,show ¬ r-p<=mp by omega])
       refine ⟨m-p,mem_range.mpr (by omega),?_,by omega⟩;have e1:m+mp-r - (m-p)=mp-(r-p):=(by omega);rw[e1];simpa only[u,w,hl,hm,↓reduceIte] using hnz
     . intro i hi hnz;rw[mem_range]at hi;have h9:i<=m:=by
        by_contra h;push Not at h;exact hnz (by rw[G4 a (by omega),zero_mul])
       have ha:m+mp-r - i<=mp:=by
        by_contra h;push Not at h;exact hnz (by rw[G4 (v:=v-1) (by omega) (by omega),mul_zero])
       have e1:m-(m-i)=i:=(by omega);have e2:mp-(r-(m-i))=m+mp-r - i:=(by omega);simp only[u,w,show m-i<=m by omega,show r-(m-i)<=mp by omega,↓reduceIte,e1,e2]
    have hb:A k=∑ p∈range (D+1),u p*w (D-p):=by
     simp only[A,shift,show 1<=k by omega,↓reduceIte];have e:k-1=m+mp-D:=(by omega);rw[e];exact g D (by omega)
    have z:A (k-1)=∑ p∈range (D+2),u p*w (D+1-p):=by
     simp only[A,shift]
     by_cases hk2':2<=k
     . simp only[show 1<=k-1 by omega,↓reduceIte];have e:k-1 - 1=m+mp-(D+1):=(by omega);rw[e];exact g (D+1) (by omega)
     ·
      omega
    have h0:A (k+1)=if 1<=D then ∑ r∈range D,u r*w (D-1 - r) else 0:=by
     simp only[A,shift,show 1<=k+1 by omega,↓reduceIte,Nat.add_sub_cancel]
     by_cases hD1:1<=D
     . simp only[hD1,↓reduceIte];have e:k=m+mp-(D-1):=(by omega);rw[e];have:=g (D-1) (by omega);rwa[show D-1+1=D by omega]at this
     . simp only[hD1,↓reduceIte];exact Ix a (by omega) (by omega)
    have hd:B k=C (v-3)*u (D+2):=by
     simp only[B,shift,show v-1<=k by omega,↓reduceIte,u,show D+2<=m by omega];congr 2;omega
    have h3:B (k+1)=C (v-3)*u (D+1):=by
     simp only[B,shift,show v-1<=k+1 by omega,↓reduceIte,u,show D+1<=m by omega];congr 2;omega
    have h4:B (k-1)=C (v-3)*u (D+3):=by
     simp only[B,shift,u]
     by_cases hv0:v-1<=k-1
     . have h7:D+3<=m:=(by omega);simp only[hv0,h7,↓reduceIte];congr 2;omega
     . have h7:¬ D+3<=m:=(by omega);simp only[hv0,h7,↓reduceIte,mul_zero]
    rw[hd,h3,h4]
    suffices hmain:2*A k*u (D+2)<=A (k-1)*u (D+1)+A (k+1)*u (D+3) by
     calc 2*A k*(C (v-3)*u (D+2))
           =C (v-3)*(2*A k*u (D+2)):=by ring
      _<=C (v-3)*(A (k-1)*u (D+1)+A (k+1)*u (D+3)):=mul_le_mul_of_nonneg_left hmain h6.le
      _=A (k-1)*(C (v-3)*u (D+1))+A (k+1)*(C (v-3)*u (D+3)):=by ring
    rw[hb,z,h0];have l:j=m+3:=(by omega);have h8:v-1=mp+3:=(by omega);simpa only[u,w,l,h8] using Yy m mp D hk hh
lemma S2 {v j t d:ℕ}(c:4<=t)(e:t<=j)(a:j<=v)(b:2*d<=t-3) : (2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t)<= (2*v-6).choose (v-3 - d)*(2*j-3 - t).choose (j-t+d):=by
 have i:∀ d',2*d'<=t-3->(2*v-6).choose (v-3 - d')*(2*j-3 - t).choose (j-t+d')*(∏ u∈range d',(v-2+u)*(j-t+1+u))=(2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t)*(∏ u∈range d',(v-3 - u)*(j-3 - u)):=by
  intro d' hd'
  induction d' with
  | zero=> simp
  | succ d' x=>
   have ih':=x (by omega);rw[prod_range_succ,prod_range_succ];have k:=Nat.choose_succ_right_eq (2*v-6) (v-3 - (d'+1));have p:v-3 - (d'+1)+1=v-3 - d':=(by omega);have q:2*v-6 - (v-3 - (d'+1))=v-2+d':=(by omega);rw[p,q]at k;have l:=Nat.choose_succ_right_eq (2*j-3 - t) (j-t+d');have r:j-t+d'+1=j-t+(d'+1):=(by omega);have s:2*j-3 - t-(j-t+d')=j-3 - d':=(by omega);rw[r,s]at l
   calc (2*v-6).choose (v-3 - (d'+1))*(2*j-3 - t).choose (j-t+(d'+1))*((∏ u∈range d',(v-2+u)*(j-t+1+u))*((v-2+d')*(j-t+1+d')))
         =((2*v-6).choose (v-3 - (d'+1))*(v-2+d'))*((2*j-3 - t).choose (j-t+(d'+1))*(j-t+1+d'))*(∏ u∈range d',(v-2+u)*(j-t+1+u)):=by ring
    _=((2*v-6).choose (v-3 - d')*(v-3 - d'))*((2*j-3 - t).choose (j-t+d')*(j-3 - d'))*(∏ u∈range d',(v-2+u)*(j-t+1+u)):=by
     rw[<- k,show j-t+1+d'=j-t+(d'+1) by omega,l]
    _=((2*v-6).choose (v-3 - d')*(2*j-3 - t).choose (j-t+d')*(∏ u∈range d',(v-2+u)*(j-t+1+u)))*((v-3 - d')*(j-3 - d')):=by ring
    _=((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t)*(∏ u∈range d',(v-3 - u)*(j-3 - u)))*((v-3 - d')*(j-3 - d')):=by rw[ih']
    _=_:=by ring
 have w:=i d b;have f:∏ u∈range d,(v-2+u)*(j-t+1+u)<=∏ u∈range d,(v-3 - u)*(j-3 - u):=by
  have g:∏ u∈range d,(v-2+u)*(j-t+1+u)=(∏ u∈range d,(v-2+u))*(∏ u∈range d,(j-t+1+u)):=prod_mul_distrib;have h:∏ u∈range d,(v-3 - u)*(j-3 - u)=(∏ u∈range d,(v-3 - u))*(∏ u∈range d,(j-3 - u)):=prod_mul_distrib;rw[g,h];rw[<- prod_range_reflect (fun u=> j-t+1+u) d,<- prod_range_reflect (fun u=> v-3 - u) d];rw[<- prod_mul_distrib,<- prod_mul_distrib];apply prod_le_prod';intro u hu;rw[mem_range]at hu
  zify [show d-1 - u<=v-3 by omega,show u<=j-3 by omega,show 3<=v by omega,show 3<=j by omega,show t<=j by omega,show 2<=v by omega,show u<=d-1 by omega,show 1<=d by omega]
  have y:2*(d:ℤ)<=(t:ℤ)-3:=(by omega);have z:(j:ℤ)<=(v:ℤ):=(by omega);have h3:(u:ℤ)+1<=(d:ℤ):=(by omega);have h4:(t:ℤ)<=(j:ℤ):=(by omega);have h5:(4:ℤ)<=(t:ℤ):=(by omega);nlinarith
 have m:0< ∏ u∈range d,(v-2+u)*(j-t+1+u):=prod_pos fun u hu=> Nat.mul_pos (by omega) (by omega);have n:(2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t)*(∏ u∈range d,(v-2+u)*(j-t+1+u))<=(2*v-6).choose (v-3 - d)*(2*j-3 - t).choose (j-t+d)*(∏ u∈range d,(v-2+u)*(j-t+1+u)):=by
  rw[w];exact Nat.mul_le_mul_left _ f
 exact Nat.le_of_mul_le_mul_right n m
lemma S3 {n j t:ℕ}(c:4<=t)(e:t<=j)(f:2*j<=n) : ((n-j - 2:ℕ):ℤ)*((j-2:ℕ):ℤ)*((t-2:ℕ):ℤ)* (C (n-j - 3)*F j (j-t))<= 2*((n-5:ℕ):ℤ)*F (n-3) (n-3 - t):=by
 set v:=n-j;have y:j<=v:=(by omega);have l:(2*n-9 - t).choose (n-3 - t)=∑ x∈range (n-3 - t+1),(2*v-6).choose x*(2*j-3 - t).choose (n-3 - t-x):=by
  have h:=Nat.add_choose_eq (2*v-6) (2*j-3 - t) (n-3 - t);have r:2*v-6+(2*j-3 - t)=2*n-9 - t:=(by omega);rw[r]at h;rw[h,Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>(2*v-6).choose a*(2*j-3 - t).choose b)]
 set m:=(t-1)/2;have p:t-2<=2*m:=(by omega);have g:m*((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t))<=(2*n-9 - t).choose (n-3 - t):=by
  rw[l]
  calc m*((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t))
        =∑ _d∈range m,(2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t):=by
         simp[sum_const,card_range]
   _<=∑ d∈range m,(2*v-6).choose (v-3 - d)*(2*j-3 - t).choose (j-t+d):=by
    apply sum_le_sum;intro d hd;rw[mem_range]at hd;exact S2 c e y (by omega)
   _=∑ x∈(range m).image (fun d=> v-3 - d),(2*v-6).choose x*(2*j-3 - t).choose (n-3 - t-x):=by
    symm;rw[sum_image]
    . apply sum_congr rfl;intro d hd;rw[mem_range]at hd;have he:n-3 - t-(v-3 - d)=j-t+d:=(by omega);rw[he]
    . intro d1 hd1 d2 hd2 h;dsimp only at h;rw[mem_coe,mem_range]at hd1 hd2;have z:d1< v-3:=(by omega);have h2:d2< v-3:=(by omega);omega
   _<=∑ x∈range (n-3 - t+1),(2*v-6).choose x*(2*j-3 - t).choose (n-3 - t-x):=by
    apply sum_le_sum_of_subset;intro x hx;rw[mem_image]at hx;obtain ⟨d,hd,rfl⟩:=hx;rw[mem_range]at hd ⊢;omega
 have s:=Hs (v-3);have u:=J7 (v:=j) (k:=j-t) (by omega) (by omega);have w:=J7 (v:=n-3) (k:=n-3 - t) (by omega) (by omega);rw[show v-3+1=v-2 by omega,show 2*(v-3)=2*v-6 by omega]at s;rw[show j-2 - (j-t)=t-2 by omega,show j-3+(j-t)=2*j-3 - t by omega]at u;rw[show n-3 - 2-(n-3 - t)=t-2 by omega,show n-3 - 2=n-5 by omega,show n-3 - 3+(n-3 - t)=2*n-9 - t by omega]at w;have q:((t-2:ℕ):ℤ)*((((2*v-6).choose (v-3):ℕ):ℤ)*(((2*j-3 - t).choose (j-t):ℕ):ℤ))<=2*(((2*n-9 - t).choose (n-3 - t):ℕ):ℤ):=by
  have z:(t-2)*((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t))<=2*(m*((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t))):=by
   have:=Nat.mul_le_mul_right ((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t)) p
   linarith
  have h2:(t-2)*((2*v-6).choose (v-3)*(2*j-3 - t).choose (j-t))<=2*(2*n-9 - t).choose (n-3 - t):=le_trans z (Nat.mul_le_mul_left 2 g);exact_mod_cast h2
 have i:(0:ℤ)<((t-2:ℕ):ℤ):=by omega
 calc ((v-2:ℕ):ℤ)*((j-2:ℕ):ℤ)*((t-2:ℕ):ℤ)*(C (v-3)*F j (j-t))
       =((t-2:ℕ):ℤ)*((((v-2:ℕ):ℤ)*C (v-3))*(((j-2:ℕ):ℤ)*F j (j-t))):=by ring
  _=((t-2:ℕ):ℤ)*((((2*v-6).choose (v-3):ℕ):ℤ)*(((t-2:ℕ):ℤ)*(((2*j-3 - t).choose (j-t):ℕ):ℤ))):=by rw[s,u]
  _=((t-2:ℕ):ℤ)*(((t-2:ℕ):ℤ)*((((2*v-6).choose (v-3):ℕ):ℤ)*(((2*j-3 - t).choose (j-t):ℕ):ℤ))):=by ring
  _<=((t-2:ℕ):ℤ)*(2*(((2*n-9 - t).choose (n-3 - t):ℕ):ℤ)):=mul_le_mul_of_nonneg_left q i.le
  _=2*(((t-2:ℕ):ℤ)*(((2*n-9 - t).choose (n-3 - t):ℕ):ℤ)):=by ring
  _=2*((n-5:ℕ):ℤ)*F (n-3) (n-3 - t):=by rw[<- w];ring
lemma Im {n j t:ℕ}(b:4<=t)(c:t<=j)(a:2*j<=n) : ((n-2 - t:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(C (n-j - 3)*F j (j-t))<= 2*((n-5:ℕ):ℤ)*F (n-3) (n-3 - t):=by
 have h:=S3 b c a;have d:((n-2 - t:ℕ):ℤ)*((t-2:ℕ):ℤ)<=((n-j - 2:ℕ):ℤ)*((j-2:ℕ):ℤ):=by
  have f:((n-j - 2:ℕ):ℤ)*((j-2:ℕ):ℤ) -
   ((n-2 - t:ℕ):ℤ)*((t-2:ℕ):ℤ)=
   (((j:ℤ)-(t:ℤ))*((n:ℤ)-(j:ℤ)-(t:ℤ))):=by
   have i:((n-j - 2:ℕ):ℤ)=(n:ℤ)-(j:ℤ)-2:=(by omega);have k:((j-2:ℕ):ℤ)=(j:ℤ)-2:=(by omega);have l:((n-2 - t:ℕ):ℤ)=(n:ℤ)-2 - (t:ℤ):=(by omega);have m:((t-2:ℕ):ℤ)=(t:ℤ)-2:=(by omega);rw[i,k,l,m];ring
  have e:0<=((j:ℤ)-(t:ℤ))*((n:ℤ)-(j:ℤ)-(t:ℤ)):=by
   have:(t:ℤ)<=(j:ℤ):=by omega
   have:(j:ℤ)+(t:ℤ)<=(n:ℤ):=by omega
   nlinarith
  linarith
 have g:0<=((t-2:ℕ):ℤ)*(C (n-j - 3)*F j (j-t)):=mul_nonneg (by positivity) (mul_nonneg (Ie _) (Gd _ _))
 calc ((n-2 - t:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(C (n-j - 3)*F j (j-t))
       =(((n-2 - t:ℕ):ℤ)*((t-2:ℕ):ℤ))*(((t-2:ℕ):ℤ)*(C (n-j - 3)*F j (j-t))):=by ring
  _<=(((n-j - 2:ℕ):ℤ)*((j-2:ℕ):ℤ))*(((t-2:ℕ):ℤ)*(C (n-j - 3)*F j (j-t))):=mul_le_mul_of_nonneg_right d g
  _=((n-j - 2:ℕ):ℤ)*((j-2:ℕ):ℤ)*((t-2:ℕ):ℤ)*(C (n-j - 3)*F j (j-t)):=by ring
  _<=2*((n-5:ℕ):ℤ)*F (n-3) (n-3 - t):=h
def V0:P1:=
 let t0:=(Iu (G0 [0,1] [18]) (G0 [0,1] [13]) 9)
 let t1:=(Iv (G0 [0,1] [18]) (G0 [0,1] [13]) 9)
 (Z (Z (Gp (Jg (G0 [0,1] [18]) (G0 [0,1] [13]) 9) 2) (W t0 t1)) (W [4] (G0 (W t0 (Oz (G0 [0,1] [18]) (G0 [0,1] [13]) 3 1 9)) (W t1 (Oz (G0 [0,1] [18]) (G0 [0,1] [13]) 4 2 9)))))
lemma Hz (x:ℤ)(a:0<=x):0<=(Mpoly_0 (x+18) (x+13) 9^2-Mpoly_m1 (x+18) (x+13) 9*Mpoly_p1 (x+18) (x+13) 9)-4*(Mpoly_m1 (x+18) (x+13) 9*Fpoly (x+18) (x+13) 3 1 9+Mpoly_p1 (x+18) (x+13) 9*Fpoly (x+18) (x+13) 4 2 9):=by
 have h:=Gu a (p:=V0) (by decide);dsimp only[V0]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Ob:P1:=
 let t0:=(G0 (W [2] [0,1]) [8])
 let t1:=(Iu t0 (G0 [0,1] [2]) 7)
 (Z (W (W (G0 [0,1] [2]) (Gp (Z (G0 [0,1] [4]) [2]) 2)) (Z (Gp (Jg t0 (G0 [0,1] [2]) 7) 2) (W t1 (Iv t0 (G0 [0,1] [2]) 7)))) (W (W (W [8] (Z t0 [5])) t1) (Oz t0 (G0 [0,1] [2]) 3 1 7)))
lemma Uv (v:ℤ)(a:0<=v):0<=(v+2)*(v+4-2)^2*(Mpoly_0 (2*v+8) (v+2) 7^2-Mpoly_m1 (2*v+8) (v+2) 7*Mpoly_p1 (2*v+8) (v+2) 7)-8*(2*v+8-5)*Mpoly_m1 (2*v+8) (v+2) 7*Fpoly (2*v+8) (v+2) 3 1 7:=by
 have h:=Gu a (p:=Ob) (by decide);dsimp only[Ob]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Oc:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[3]])
 let t1:=(V t0 [[2]])
 let t2:=(G6 (V (J [[],[1]] [[4]]) [[2]]) 2)
 let t3:=(G6 (J [[],[1]] [[4]]) 2)
 let t4:=(J (J [[0,1]] (I [[2]] [[],[1]])) [[9]])
 let t5:=(R9 t4 t0 9)
 let t6:=(Ra t4 t0 9)
 (V (I (I (I (I t0 t1) t2) t3) (V (G6 (Uu t4 t0 9) 2) (I t5 t6))) (I (I [[8]] (V t4 [[5]])) (J (I (I (I t1 t3) t5) (S0 t4 t0 3 1 9)) (I (I (I t0 t2) t6) (S0 t4 t0 3 3 9)))))
lemma Uw (u v:ℤ)(a:0<=u)(b:0<=v):0<=(u+v+3)*(u+v+3-2)*(v+4-2)^2*(v+4)^2*(Mpoly_0 (u+2*v+9) (u+v+3) 9^2-Mpoly_m1 (u+2*v+9) (u+v+3) 9*Mpoly_p1 (u+2*v+9) (u+v+3) 9)-8*(u+2*v+9-5)*((u+v+3-2)*(v+4)^2*Mpoly_m1 (u+2*v+9) (u+v+3) 9*Fpoly (u+2*v+9) (u+v+3) 3 1 9+(u+v+3)*(v+4-2)^2*Mpoly_p1 (u+2*v+9) (u+v+3) 9*Fpoly (u+2*v+9) (u+v+3) 3 3 9):=by
 have h:=Io a b (p:=Oc) (by decide);dsimp only[Oc]at h;simp only[Gj,Gq,Hy,Gk,S1,Vv,Vw,Gr,Ga,Gw,Gx]at h;exact h
lemma M_log_concave {n k:ℕ}(hn:18<=n)(hk1:1<=k)(hk2:k<=n-5) : 0<=M n k^2-M n (k-1)*M n (k+1):=by
 by_cases hk3:3<=k
 . set c:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set e:ℤ:=((n+k-7).factorial:ℤ);have g:0< c:=(by positivity);apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos g);have i:c^2*(M n k^2-M n (k-1)*M n (k+1))=(c*M n k)^2-(c*M n (k-1))*(c*M n (k+1)):=(by ring);rw[i,I8 (s:=7) hk3 hk2 (by omega) (by omega),I6 (s:=7) (by omega) (by omega) (by omega) (by omega),I9 (s:=7) hk1 hk2 (by omega) (by omega)];have r:(e*Mpoly_0 n k 7)^2-(e*Mpoly_m1 n k 7)*(e*Mpoly_p1 n k 7)=e^2*(Mpoly_0 n k 7^2-Mpoly_m1 n k 7*Mpoly_p1 n k 7):=(by ring);rw[r];apply mul_nonneg (sq_nonneg _);set a:ℤ:=(k:ℤ)-3;set b:ℤ:=(n:ℤ)-5 - (k:ℤ);have h:=B6 a b (by omega) (by omega);unfold Mpoly_0 Mpoly_m1 Mpoly_p1 Fpoly Fpoly_p1;simp only[prod_range_succ,prod_range_zero,one_mul,mul_one];rw[show (k:ℤ)=a+3 by omega,show (n:ℤ)=a+b+8 by omega];exact le_trans h (le_of_eq (by ring))
 . set x:ℤ:=(n:ℤ)-18;have t:0<=x:=(by omega);have d:(n:ℤ)=x+18:=(by omega);have f:((n-1:ℕ):ℤ)=x+17:=(by omega);interval_cases k
   . unfold M shift;simp only[show ¬ (1:ℕ)<=0 by omega,show ¬ (2:ℕ)<=0 by omega,show (1:ℕ)<=1 by omega,show ¬ (2:ℕ)<=1 by omega,show (1:ℕ)<=2 by omega,show (2:ℕ)<=2 by omega,↓reduceIte,Nat.sub_self,show 2-1=1 by omega,I3,Je (v:=n-1) (by omega),Je (v:=n) (by omega)];have u:=Ik (v:=n-1) (by omega);nlinarith [u,d,f,t]
   . unfold M shift;simp only[show (1:ℕ)<=1 by omega,show ¬ (2:ℕ)<=1 by omega,show (1:ℕ)<=2 by omega,show (2:ℕ)<=2 by omega,show (1:ℕ)<=3 by omega,show (2:ℕ)<=3 by omega,↓reduceIte,Nat.sub_self,show 2-1=1 by omega,show 3-1=2 by omega,show 2+1=3 by rfl,I3,Je (v:=n-1) (by omega),Je (v:=n) (by omega)];have l:=Ik (v:=n) (by omega);have m:=Ik (v:=n-1) (by omega);have p:=Jf (v:=n-1) (by omega)
     have j:12*((((n:ℤ)-3)+F (n-1) 2+(((n-1:ℕ):ℤ)-3)-2)^2 -
      (1+(((n-1:ℕ):ℤ)-3)+1)*(F n 2+F (n-1) 3+F (n-1) 2-2*(((n-1:ℕ):ℤ)-3)))=
      3*(2*((n:ℤ)-3)+2*F (n-1) 2+2*(((n-1:ℕ):ℤ)-3)-4)^2 -
      (2+(((n-1:ℕ):ℤ)-3))*(6*(2*F n 2)+2*(6*F (n-1) 3)+6*(2*F (n-1) 2)-24*(((n-1:ℕ):ℤ)-3)):=by ring
     rw[l,m,p,d,f]at j;have q:0<=3*(2*(x+18-3)+(x+17-4)*(x+17-1)+2*(x+17-3)-4)^2 -
      (2+(x+17-3))*(6*((x+18-4)*(x+18-1))+2*((x+17-5)*(x+17-1)*(x+17))+6*((x+17-4)*(x+17-1)) -
       24*(x+17-3)):=by
      have w:3*(2*(x+18-3)+(x+17-4)*(x+17-1)+2*(x+17-3)-4)^2 -
       (2+(x+17-3))*(6*((x+18-4)*(x+18-1))+2*((x+17-5)*(x+17-1)*(x+17))+6*((x+17-4)*(x+17-1)) -
        24*(x+17-3))=
       64044+x*(16256+x*(1535+x*(64+x))):=by ring
      rw[w];positivity
     rw[d,f];norm_num at*;linarith
theorem Ba {n j k:ℕ}(d:18<=n)(e:3<=j)(b:2*j<=n)(c:1<=k)(a:k<=n-5) : 4*(M n (k-1)*(C (n-j - 3)*shift (F j) (n-j - 1) (k+1))+ M n (k+1)*(C (n-j - 3)*shift (F j) (n-j - 1) (k-1)))<= M n k^2-M n (k-1)*M n (k+1):=by
 set v:=n-j;set t:=n-2 - k;have hr:3<=t:=(by omega);have ha:0<=M n k^2-M n (k-1)*M n (k+1):=M_log_concave d c a
 by_cases hjt:j< t
 . have hh:shift (F j) (v-1) (k+1)=0:=by
    unfold shift;rw[if_neg (by omega)]
   have hi:shift (F j) (v-1) (k-1)=0:=by
    unfold shift;rw[if_neg (by omega)]
   rw[hh,hi];linarith
 . push Not at hjt
   by_cases ht3':t=3
   ·
    have y:k=n-5:=(by omega);subst y;have r:C (v-3)*shift (F j) (v-1) (n-5+1)<=C (n-6):=by
     unfold shift;simp only[show v-1<=n-5+1 by omega,↓reduceIte,show n-5+1-(v-1)=j-3 by omega,Jd e];have h:=Y7 (v-3) (j-3);rwa[show v-3+(j-3)=n-6 by omega]at h
    have u:C (v-3)*shift (F j) (v-1) (n-5 - 1)<=C (n-7):=by
     unfold shift
     by_cases hj5:5<=j
     . simp only[show v-1<=n-5 - 1 by omega,↓reduceIte,show n-5 - 1-(v-1)=j-5 by omega];have z:=Im (n:=n) (j:=j) (t:=5) (by omega) hj5 b;have w:=I5 (n-6) 1 (by omega);have hb:=V8 (n-7);rw[show n-6+3=n-3 by omega,show n-6 - 1-1=n-8 by omega,show 2*(n-6)-1=2*n-13 by omega,show n-6 - 1=n-3 - 4 by omega,O1 (v:=n-3) (by omega),show n-3 - 3=n-6 by omega,show n-3 - 4=n-7 by omega]at w;rw[show n-7+1=n-6 by omega,show n-7+2=n-5 by omega,show 2*(n-7)+1=2*n-13 by omega]at hb;have hq:((n-5:ℕ):ℤ)*F (n-3) (n-8)=3*((n-7:ℕ):ℤ)*C (n-7):=by
        have hs:(0:ℤ)<2*((2*n-13:ℕ):ℤ):=(by omega);have h1:2*((2*n-13:ℕ):ℤ)*(((n-5:ℕ):ℤ)*F (n-3) (n-8))=((n-5:ℕ):ℤ)*(2*((2*n-13:ℕ):ℤ)*F (n-3) (n-8)):=(by ring);rw[show (1+1:ℕ)=2 by rfl,show (1+2:ℕ)=3 by rfl]at w;push_cast at w;have h2:((n-5:ℕ):ℤ)*(2*((2*n-13:ℕ):ℤ)*F (n-3) (n-8))=3*((n-7:ℕ):ℤ)*(((n-5:ℕ):ℤ)*C (n-6)):=by
         rw[w];ring
        rw[hb]at h2;nlinarith
       have ht:0<=C (n-7):=Ie _;have h3:(0:ℤ)<((n-7:ℕ):ℤ)*9:=(by omega);rw[show n-2 - 5=n-7 by omega,show 5-2=3 by omega,show n-3 - 5=n-8 by omega]at z;norm_num at z;have h9:((n-7:ℕ):ℤ)*9*(C (v-3)*F j (j-5))<=6*((n-7:ℕ):ℤ)*C (n-7):=by
        have:2*((n-5:ℕ):ℤ)*F (n-3) (n-8)=6*((n-7:ℕ):ℤ)*C (n-7):=by
         linarith
        linarith [z]
       nlinarith
     . simp only[show ¬ v-1<=n-5 - 1 by omega,↓reduceIte,mul_zero];exact Ie _
    have q:0<=M n (n-5 - 1):=Go (by omega) (by omega);have h4:0<=M n (n-5+1):=Go (by omega) (by omega)
    suffices h1:4*(M n (n-5 - 1)*C (n-6)+M n (n-5+1)*C (n-7))<=M n (n-5)^2-M n (n-5 - 1)*M n (n-5+1) by
     nlinarith [mul_le_mul_of_nonneg_left r q,mul_le_mul_of_nonneg_left u h4]
    set f:ℤ:=((n-5+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+(n-5)-9).factorial:ℤ);have i:0< f:=by positivity
    suffices h0:0<=f^2*((M n (n-5)^2-M n (n-5 - 1)*M n (n-5+1)) -
     4*(M n (n-5 - 1)*C (n-6)+M n (n-5+1)*C (n-7))) by
     have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos i);linarith
    have l:f^2*((M n (n-5)^2-M n (n-5 - 1)*M n (n-5+1)) -
     4*(M n (n-5 - 1)*C (n-6)+M n (n-5+1)*C (n-7)))=
     ((f*M n (n-5))^2-(f*M n (n-5 - 1))*(f*M n (n-5+1))) -
     4*((f*M n (n-5 - 1))*(f*C (n-6))+(f*M n (n-5+1))*(f*C (n-7))):=by ring
    rw[l,I8 (s:=9) (by omega) (le_refl _) (by omega) (by omega),I6 (s:=9) (by omega) (by omega) (by omega) (by omega),I9 (s:=9) (by omega) (le_refl _) (by omega) (by omega)];have hc:f*C (n-6)=g*Fpoly n ((n-5:ℕ):ℤ) 3 1 9:=by
     rw[show n-6=n-3 - 3 by omega,<- Jd (v:=n-3) (by omega)];have h:=G1 n (n-5) 3 1 9 (by omega) (by omega) (by omega) (by omega) (by omega);rwa[show n-5 - 1=n-3 - 3 by omega]at h
    have hd:f*C (n-7)=g*Fpoly n ((n-5:ℕ):ℤ) 4 2 9:=by
     rw[show n-7=n-4 - 3 by omega,<- Jd (v:=n-4) (by omega)];have h:=G1 n (n-5) 4 2 9 (by omega) (by omega) (by omega) (by omega) (by omega);rwa[show n-5 - 2=n-4 - 3 by omega]at h
    rw[hc,hd];have hf:((g*Mpoly_0 n ((n-5:ℕ):ℤ) 9)^2-(g*Mpoly_m1 n ((n-5:ℕ):ℤ) 9)*(g*Mpoly_p1 n ((n-5:ℕ):ℤ) 9)) -
     4*((g*Mpoly_m1 n ((n-5:ℕ):ℤ) 9)*(g*Fpoly n ((n-5:ℕ):ℤ) 3 1 9)+(g*Mpoly_p1 n ((n-5:ℕ):ℤ) 9)*(g*Fpoly n ((n-5:ℕ):ℤ) 4 2 9))=
     g^2*((Mpoly_0 n ((n-5:ℕ):ℤ) 9^2-Mpoly_m1 n ((n-5:ℕ):ℤ) 9*Mpoly_p1 n ((n-5:ℕ):ℤ) 9) -
      4*(Mpoly_m1 n ((n-5:ℕ):ℤ) 9*Fpoly n ((n-5:ℕ):ℤ) 3 1 9+Mpoly_p1 n ((n-5:ℕ):ℤ) 9*Fpoly n ((n-5:ℕ):ℤ) 4 2 9)):=by ring
    rw[hf];apply mul_nonneg (sq_nonneg _);set x:ℤ:=(n:ℤ)-18;rw[show (n:ℤ)=x+18 by omega,show ((n-5:ℕ):ℤ)=x+13 by omega];exact Hz x (by omega)
   ·
    have hk:4<=t:=(by omega);have he:((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(C (v-3)*shift (F j) (v-1) (k+1))<=2*((n-5:ℕ):ℤ)*F (n-3) (k-1):=by
     unfold shift;simp only[show v-1<=k+1 by omega,↓reduceIte,show k+1-(v-1)=j-t by omega];have h:=Im hk hjt b;rwa[show n-2 - t=k by omega,show n-3 - t=k-1 by omega]at h
    by_cases hedge:k=t-2
    ·
     have hl:shift (F j) (v-1) (k-1)=0:=by unfold shift;rw[if_neg (by omega)]
     rw[hl,mul_zero,mul_zero,add_zero];have m:(0:ℤ)<((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2:=by
      have:0< k:=by omega
      have:0< t-2:=by omega
      positivity
     have q:0<=M n (k-1):=Go (by omega) (by omega)
     suffices hpol:8*((n-5:ℕ):ℤ)*M n (k-1)*F (n-3) (k-1)<=((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) by
      have h1:((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(4*(M n (k-1)*(C (v-3)*shift (F j) (v-1) (k+1))))<=8*((n-5:ℕ):ℤ)*M n (k-1)*F (n-3) (k-1):=by
       have:=mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num:(0:ℤ)<=4) q)
       linarith
      exact le_of_mul_le_mul_left (le_trans h1 hpol) m
     have hm:n=2*t:=(by omega);have h5:3<=k:=(by omega);set f:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+k-7).factorial:ℤ);have i:0< f:=by positivity
     suffices h0:0<=f^2*(((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) -
      8*((n-5:ℕ):ℤ)*M n (k-1)*F (n-3) (k-1)) by
      have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos i);linarith
     have l:f^2*(((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) -
      8*((n-5:ℕ):ℤ)*M n (k-1)*F (n-3) (k-1))=
      ((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((f*M n k)^2-(f*M n (k-1))*(f*M n (k+1))) -
      8*((n-5:ℕ):ℤ)*(f*M n (k-1))*(f*F (n-3) (k-1)):=by ring
     rw[l,I8 (s:=7) h5 a (by omega) (by omega),I6 (s:=7) (by omega) (by omega) (by omega) (by omega),I9 (s:=7) c a (by omega) (by omega),G1 n k 3 1 7 (by omega) (by omega) (by omega) (by omega) (by omega)];have hf:((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((g*Mpoly_0 n k 7)^2-(g*Mpoly_m1 n k 7)*(g*Mpoly_p1 n k 7)) -
      8*((n-5:ℕ):ℤ)*(g*Mpoly_m1 n k 7)*(g*Fpoly n k 3 1 7)=
      g^2*(((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(Mpoly_0 n k 7^2-Mpoly_m1 n k 7*Mpoly_p1 n k 7) -
       8*((n-5:ℕ):ℤ)*Mpoly_m1 n k 7*Fpoly n k 3 1 7):=by ring
     rw[hf];apply mul_nonneg (sq_nonneg _);set p:ℤ:=(t:ℤ)-4;have h6:((n-5:ℕ):ℤ)=2*p+8-5:=(by omega);have h7:((t-2:ℕ):ℤ)=p+4-2:=(by omega);rw[h6,h7,show (k:ℤ)=p+2 by omega,show (n:ℤ)=2*p+8 by omega];exact Uv p (by omega)
    ·
     have hu:t-1<=k:=(by omega);have ho:((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*(C (v-3)*shift (F j) (v-1) (k-1))<=2*((n-5:ℕ):ℤ)*F (n-3) (k-3):=by
      unfold shift
      by_cases hjt2:t+2<=j
      . simp only[show v-1<=k-1 by omega,↓reduceIte,show k-1 - (v-1)=j-(t+2) by omega];have h:=Im (n:=n) (j:=j) (t:=t+2) (by omega) hjt2 b;rwa[show n-2 - (t+2)=k-2 by omega,show t+2-2=t by omega,show n-3 - (t+2)=k-3 by omega]at h
      . simp only[show ¬ v-1<=k-1 by omega,↓reduceIte,mul_zero];exact mul_nonneg (by positivity) (Gd _ _)
     have q:0<=M n (k-1):=Go (by omega) (by omega);have h4:0<=M n (k+1):=Go (by omega) (by omega);have h8:(0:ℤ)<((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2:=by
      have:0< k:=by omega
      have:0< k-2:=by omega
      have:0< t-2:=by omega
      have:0< t:=by omega
      positivity
     suffices hpol:8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*M n (k-1)*F (n-3) (k-1)+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*M n (k+1)*F (n-3) (k-3))<=((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) by
      have h1:=mul_le_mul_of_nonneg_left he
       (mul_nonneg (mul_nonneg (by norm_num:(0:ℤ)<=4) q) (by positivity:(0:ℤ)<=((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2))
      have h2:=mul_le_mul_of_nonneg_left ho
       (mul_nonneg (mul_nonneg (by norm_num:(0:ℤ)<=4) h4) (by positivity:(0:ℤ)<=((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2))
      have hg:((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*(4*(M n (k-1)*(C (v-3)*shift (F j) (v-1) (k+1))+M n (k+1)*(C (v-3)*shift (F j) (v-1) (k-1))))<=8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*M n (k-1)*F (n-3) (k-1)+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*M n (k+1)*F (n-3) (k-3)):=(by linarith);exact le_of_mul_le_mul_left (le_trans hg hpol) h8
     have h5:3<=k:=(by omega);set f:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+k-9).factorial:ℤ);have i:0< f:=by positivity
     suffices h0:0<=f^2*(((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) -
      8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*M n (k-1)*F (n-3) (k-1)+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*M n (k+1)*F (n-3) (k-3))) by
      have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos i);linarith
     have l:f^2*(((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*(M n k^2-M n (k-1)*M n (k+1)) -
      8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*M n (k-1)*F (n-3) (k-1)+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*M n (k+1)*F (n-3) (k-3)))=
      ((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*((f*M n k)^2-(f*M n (k-1))*(f*M n (k+1))) -
      8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*(f*M n (k-1))*(f*F (n-3) (k-1))+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(f*M n (k+1))*(f*F (n-3) (k-3))):=by ring
     rw[l,I8 (s:=9) h5 a (by omega) (by omega),I6 (s:=9) (by omega) (by omega) (by omega) (by omega),I9 (s:=9) c a (by omega) (by omega),G1 n k 3 1 9 (by omega) (by omega) (by omega) (by omega) (by omega),G1 n k 3 3 9 (by omega) (by omega) (by omega) (by omega) (by omega)];have hf:((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*((g*Mpoly_0 n k 9)^2-(g*Mpoly_m1 n k 9)*(g*Mpoly_p1 n k 9)) -
      8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*(g*Mpoly_m1 n k 9)*(g*Fpoly n k 3 1 9)+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*(g*Mpoly_p1 n k 9)*(g*Fpoly n k 3 3 9))=
      g^2*(((k:ℕ):ℤ)*((k-2:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*((t:ℕ):ℤ)^2*(Mpoly_0 n k 9^2-Mpoly_m1 n k 9*Mpoly_p1 n k 9) -
      8*((n-5:ℕ):ℤ)*(((k-2:ℕ):ℤ)*((t:ℕ):ℤ)^2*Mpoly_m1 n k 9*Fpoly n k 3 1 9+((k:ℕ):ℤ)*((t-2:ℕ):ℤ)^2*Mpoly_p1 n k 9*Fpoly n k 3 3 9)):=by ring
     rw[hf];apply mul_nonneg (sq_nonneg _);set uu:ℤ:=(k:ℤ)-((t:ℤ)-1);set p:ℤ:=(t:ℤ)-4;have h6:((k-2:ℕ):ℤ)=uu+p+3-2:=(by omega);have h7:((t-2:ℕ):ℤ)=p+4-2:=(by omega);have hp:((n-5:ℕ):ℤ)=uu+2*p+9-5:=(by omega);rw[h6,h7,hp,show (k:ℤ)=uu+p+3 by omega,show (t:ℤ)=p+4 by omega,show (n:ℤ)=uu+2*p+9 by omega];exact Uw uu p (by omega) (by omega)
def Uc:P1:=
 let t0:=(Z (G0 [0,1] [18]) [2])
 (Z (W [3] (Z (W [2] (Gp t0 2)) (Z (Z (Gp (G0 [0,1] [18]) 2) (W [3] (G0 [0,1] [18]))) [8]))) (W [16] t0))
lemma Yz (x:ℤ)(a:0<=x):0<=3*(2*((x+18)-2)^2-((x+18)^2-3*(x+18)-8))-16*((x+18)-2):=by
 have h:=Gu a (p:=Uc) (by decide);dsimp only[Uc]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Ud:P1:=
 let t0:=(Z (G0 (G0 (W [2] (G0 [0,1] [15])) (W (G0 [0,1] [13]) (G0 [0,1] [16]))) (W [2] (G0 [0,1] [14]))) [4])
 (Z (W [3] (Z (W [3] (Gp t0 2)) (W (W [2] (G0 [0,1] [16])) (Z (G0 (G0 (W (W [3] (G0 [0,1] [14])) (G0 [0,1] [17])) (W (W (G0 [0,1] [12]) (G0 [0,1] [16])) (G0 [0,1] [17]))) (W (W [3] (G0 [0,1] [13])) (G0 [0,1] [16]))) (W [12] (G0 [0,1] [14])))))) (W (W [48] t0) (G0 [0,1] [11])))
lemma A3 (x:ℤ)(a:0<=x):0<=3*(3*(2*(x+15)+(x+13)*(x+16)+2*(x+14)-4)^2-2*(x+16)*(3*(x+14)*(x+17)+(x+12)*(x+16)*(x+17)+3*(x+13)*(x+16)-12*(x+14)))-48*(2*(x+15)+(x+13)*(x+16)+2*(x+14)-4)*(x+11):=by
 have h:=Gu a (p:=Ud) (by decide);dsimp only[Ud]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Rk:P1:=
 let t0:=(Jg (G0 [0,1] [18]) [3] 8)
 (Z (W [3] (Z (Gp t0 2) (W (Iu (G0 [0,1] [18]) [3] 8) (Iv (G0 [0,1] [18]) [3] 8)))) (W (W [5] t0) (Oz (G0 [0,1] [18]) [3] 4 1 8)))
lemma Xw (x:ℤ)(a:0<=x):0<=3*(Mpoly_0 (x+18) 3 8^2-Mpoly_m1 (x+18) 3 8*Mpoly_p1 (x+18) 3 8)-5*Mpoly_0 (x+18) 3 8*Fpoly (x+18) 3 4 1 8:=by
 have h:=Gu a (p:=Rk) (by decide);dsimp only[Rk]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Rl:P1:=(Z (W (W [16] (Iu (G0 [0,1] [18]) [3] 8)) (Iv (G0 [0,1] [18]) [3] 8)) (W [9] (Gp (Jg (G0 [0,1] [18]) [3] 8) 2)))
lemma Xx (x:ℤ)(a:0<=x):0<=16*Mpoly_m1 (x+18) 3 8*Mpoly_p1 (x+18) 3 8-9*Mpoly_0 (x+18) 3 8^2:=by
 have h:=Gu a (p:=Rl) (by decide);dsimp only[Rl]at h;simp only[G7,Gb,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Rm:P1:=
 let t0:=(Jg (G0 [0,1] [18]) [4] 8)
 (Z (W [3] (Z (Gp t0 2) (W (Iu (G0 [0,1] [18]) [4] 8) (Iv (G0 [0,1] [18]) [4] 8)))) (W (W [5] t0) (Oz (G0 [0,1] [18]) [4] 4 1 8)))
lemma Xy (x:ℤ)(a:0<=x):0<=3*(Mpoly_0 (x+18) 4 8^2-Mpoly_m1 (x+18) 4 8*Mpoly_p1 (x+18) 4 8)-5*Mpoly_0 (x+18) 4 8*Fpoly (x+18) 4 4 1 8:=by
 have h:=Gu a (p:=Rm) (by decide);dsimp only[Rm]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Rn:P1:=(Z (W (W [16] (Iu (G0 [0,1] [18]) [4] 8)) (Iv (G0 [0,1] [18]) [4] 8)) (W [9] (Gp (Jg (G0 [0,1] [18]) [4] 8) 2)))
lemma Xz (x:ℤ)(a:0<=x):0<=16*Mpoly_m1 (x+18) 4 8*Mpoly_p1 (x+18) 4 8-9*Mpoly_0 (x+18) 4 8^2:=by
 have h:=Gu a (p:=Rn) (by decide);dsimp only[Rn]at h;simp only[G7,Gb,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Ue:P1:=
 let t0:=(Jg (G0 [0,1] [18]) (G0 [0,1] [12]) 8)
 (Z (W [3] (Z (Gp t0 2) (W (Iu (G0 [0,1] [18]) (G0 [0,1] [12]) 8) (Iv (G0 [0,1] [18]) (G0 [0,1] [12]) 8)))) (W (W [8] t0) (Oz (G0 [0,1] [18]) (G0 [0,1] [12]) 4 1 8)))
lemma A5 (x:ℤ)(a:0<=x):0<=3*(Mpoly_0 (x+18) (x+12) 8^2-Mpoly_m1 (x+18) (x+12) 8*Mpoly_p1 (x+18) (x+12) 8)-8*Mpoly_0 (x+18) (x+12) 8*Fpoly (x+18) (x+12) 4 1 8:=by
 have h:=Gu a (p:=Ue) (by decide);dsimp only[Ue]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Uf:P1:=
 let t0:=(Jg (G0 [0,1] [18]) (G0 [0,1] [11]) 8)
 (Z (W [3] (Z (Gp t0 2) (W (Iu (G0 [0,1] [18]) (G0 [0,1] [11]) 8) (Iv (G0 [0,1] [18]) (G0 [0,1] [11]) 8)))) (W (W [8] t0) (Oz (G0 [0,1] [18]) (G0 [0,1] [11]) 4 1 8)))
lemma A6 (x:ℤ)(a:0<=x):0<=3*(Mpoly_0 (x+18) (x+11) 8^2-Mpoly_m1 (x+18) (x+11) 8*Mpoly_p1 (x+18) (x+11) 8)-8*Mpoly_0 (x+18) (x+11) 8*Fpoly (x+18) (x+11) 4 1 8:=by
 have h:=Gu a (p:=Uf) (by decide);dsimp only[Uf]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Ug:P1:=
 let t0:=(Iu (G0 [0,1] [18]) (G0 [0,1] [10]) 8)
 let t1:=(Iv (G0 [0,1] [18]) (G0 [0,1] [10]) 8)
 let t2:=(Oz (G0 [0,1] [18]) (G0 [0,1] [10]) 4 1 8)
 let t3:=(Jg (G0 [0,1] [18]) (G0 [0,1] [10]) 8)
 (Z (W (W (W [32] t0) t1) (Gp t2 2)) (Gp (Z (W (W [8] t3) t2) (W [3] (Z (Gp t3 2) (W t0 t1)))) 2))
lemma A7 (x:ℤ)(a:0<=x):0<=32*Mpoly_m1 (x+18) (x+10) 8*Mpoly_p1 (x+18) (x+10) 8*Fpoly (x+18) (x+10) 4 1 8^2-(8*Mpoly_0 (x+18) (x+10) 8*Fpoly (x+18) (x+10) 4 1 8-3*(Mpoly_0 (x+18) (x+10) 8^2-Mpoly_m1 (x+18) (x+10) 8*Mpoly_p1 (x+18) (x+10) 8))^2:=by
 have h:=Gu a (p:=Ug) (by decide);dsimp only[Ug]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Uh:P1:=
 let t0:=(Iu (G0 [0,1] [18]) (G0 [0,1] [9]) 8)
 let t1:=(Iv (G0 [0,1] [18]) (G0 [0,1] [9]) 8)
 let t2:=(Oz (G0 [0,1] [18]) (G0 [0,1] [9]) 4 1 8)
 let t3:=(Jg (G0 [0,1] [18]) (G0 [0,1] [9]) 8)
 (Z (W (W (W [32] t0) t1) (Gp t2 2)) (Gp (Z (W (W [8] t3) t2) (W [3] (Z (Gp t3 2) (W t0 t1)))) 2))
lemma A8 (x:ℤ)(a:0<=x):0<=32*Mpoly_m1 (x+18) (x+9) 8*Mpoly_p1 (x+18) (x+9) 8*Fpoly (x+18) (x+9) 4 1 8^2-(8*Mpoly_0 (x+18) (x+9) 8*Fpoly (x+18) (x+9) 4 1 8-3*(Mpoly_0 (x+18) (x+9) 8^2-Mpoly_m1 (x+18) (x+9) 8*Mpoly_p1 (x+18) (x+9) 8))^2:=by
 have h:=Gu a (p:=Uh) (by decide);dsimp only[Uh]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Ju:P2:=
 let t0:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[16]])
 (V (I (I (I [[4]] (R9 t0 (J [[0,1]] [[5]]) 8)) (Ra t0 (J [[0,1]] [[5]]) 8)) (J [[0,1]] [[3]])) (I (G6 (Uu t0 (J [[0,1]] [[5]]) 8) 2) (J [[0,1]] [[5]])))
lemma Su (a b:ℤ)(c:0<=a)(d:0<=b):0<=4*Mpoly_m1 (2*a+b+16) (a+5) 8*Mpoly_p1 (2*a+b+16) (a+5) 8*(a+3)-Mpoly_0 (2*a+b+16) (a+5) 8^2*(a+5):=by
 have h:=Io c d (p:=Ju) (by decide);dsimp only[Ju]at h;simp only[Gj,Gq,Gk,S1,Vv,Vw,Gr,Ga,Gw,Gx]at h;exact h
def Jv:P2:=
 let t0:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[16]])
 let t1:=(Uu t0 (J [[0,1]] [[5]]) 8)
 let t2:=(R9 t0 (J [[0,1]] [[5]]) 8)
 let t3:=(Ra t0 (J [[0,1]] [[5]]) 8)
 let t4:=(S0 t0 (J [[0,1]] [[5]]) 4 1 8)
 (V (I (I (V (G6 t1 2) (I t2 t3)) (V (I [[36]] t1) (I [[64]] t4))) (J [[0,1]] [[5]])) (I (I (I [[128]] t2) t3) t4))
lemma Sv (a b:ℤ)(c:0<=a)(d:0<=b):0<=(Mpoly_0 (2*a+b+16) (a+5) 8^2-Mpoly_m1 (2*a+b+16) (a+5) 8*Mpoly_p1 (2*a+b+16) (a+5) 8)*(36*Mpoly_0 (2*a+b+16) (a+5) 8-64*Fpoly (2*a+b+16) (a+5) 4 1 8)*(a+5)-128*Mpoly_m1 (2*a+b+16) (a+5) 8*Mpoly_p1 (2*a+b+16) (a+5) 8*Fpoly (2*a+b+16) (a+5) 4 1 8:=by
 have h:=Io c d (p:=Jv) (by decide);dsimp only[Jv]at h;simp only[Gj,Gq,Hy,Gk,S1,Vv,Vw,Gr,Ga,Gw,Gx]at h;exact h
def J8:P2:=
 let t0:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[17]])
 let t1:=(J (J [[0,1]] [[],[1]]) [[6]])
 let t2:=(G6 (J [[0,1]] [[7]]) 2)
 let t3:=(I t2 t0)
 (V (I (I (I [[4]] (R9 t0 t1 8)) (Ra t0 t1 8)) (V t3 (J (I [[15]] t0) (I [[5]] t2)))) (I (G6 (Uu t0 t1 8) 2) t3))
lemma Rq (a b:ℤ)(c:0<=a)(d:0<=b):0<=4*Mpoly_m1 (2*a+b+17) (a+b+6) 8*Mpoly_p1 (2*a+b+17) (a+b+6) 8*((a+7)^2*(2*a+b+17)-(15*(2*a+b+17)+5*(a+7)^2))-Mpoly_0 (2*a+b+17) (a+b+6) 8^2*((a+7)^2*(2*a+b+17)):=by
 have h:=Io c d (p:=J8) (by decide);dsimp only[J8]at h;simp only[Gj,Gq,Gk,S1,Vv,Vw,Gr,Ga,Gw,Gx]at h;exact h
def J9:P2:=
 let t0:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[17]])
 let t1:=(J (J [[0,1]] [[],[1]]) [[6]])
 let t2:=(Uu t0 t1 8)
 let t3:=(R9 t0 t1 8)
 let t4:=(Ra t0 t1 8)
 let t5:=(S0 t0 t1 4 1 8)
 let t6:=(G6 (J [[0,1]] [[7]]) 2)
 (V (I (I (V (G6 t2 2) (I t3 t4)) (V (I [[36]] t2) (I [[64]] t5))) (I t6 t0)) (I (I (I (I [[64]] t3) t4) t5) (J (I [[15]] t0) (I [[5]] t6))))
lemma Rr (a b:ℤ)(c:0<=a)(d:0<=b):0<=(Mpoly_0 (2*a+b+17) (a+b+6) 8^2-Mpoly_m1 (2*a+b+17) (a+b+6) 8*Mpoly_p1 (2*a+b+17) (a+b+6) 8)*(36*Mpoly_0 (2*a+b+17) (a+b+6) 8-64*Fpoly (2*a+b+17) (a+b+6) 4 1 8)*((a+7)^2*(2*a+b+17))-64*Mpoly_m1 (2*a+b+17) (a+b+6) 8*Mpoly_p1 (2*a+b+17) (a+b+6) 8*Fpoly (2*a+b+17) (a+b+6) 4 1 8*(15*(2*a+b+17)+5*(a+7)^2):=by
 have h:=Io c d (p:=J9) (by decide);dsimp only[J9]at h;simp only[Gj,Gq,Hy,Gk,S1,Vv,Vw,Gr,Ga,Gw,Gx]at h;exact h
def Ja:P1:=
 let t0:=(W [36] (G0 [0,1] [18]))
 (Z (W (W (W [4] (Iu (G0 [0,1] [18]) (G0 [0,1] [8]) 8)) (Iv (G0 [0,1] [18]) (G0 [0,1] [8]) 8)) (Z t0 (G0 (W [15] (G0 [0,1] [18])) [180]))) (W (Gp (Jg (G0 [0,1] [18]) (G0 [0,1] [8]) 8) 2) t0))
lemma Rs (b:ℤ)(a:0<=b):0<=4*Mpoly_m1 (b+18) (b+8) 8*Mpoly_p1 (b+18) (b+8) 8*(36*(b+18)-(15*(b+18)+180))-Mpoly_0 (b+18) (b+8) 8^2*(36*(b+18)):=by
 have h:=Gu a (p:=Ja) (by decide);dsimp only[Ja]at h;simp only[G7,Gb,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Jb:P1:=
 let t0:=(Jg (G0 [0,1] [18]) (G0 [0,1] [8]) 8)
 let t1:=(Iu (G0 [0,1] [18]) (G0 [0,1] [8]) 8)
 let t2:=(Iv (G0 [0,1] [18]) (G0 [0,1] [8]) 8)
 let t3:=(Oz (G0 [0,1] [18]) (G0 [0,1] [8]) 4 1 8)
 (Z (W (W (Z (Gp t0 2) (W t1 t2)) (Z (W [36] t0) (W [64] t3))) (W [36] (G0 [0,1] [18]))) (W (W (W (W [64] t1) t2) t3) (G0 (W [15] (G0 [0,1] [18])) [180])))
lemma Rt (b:ℤ)(a:0<=b):0<=(Mpoly_0 (b+18) (b+8) 8^2-Mpoly_m1 (b+18) (b+8) 8*Mpoly_p1 (b+18) (b+8) 8)*(36*Mpoly_0 (b+18) (b+8) 8-64*Fpoly (b+18) (b+8) 4 1 8)*(36*(b+18))-64*Mpoly_m1 (b+18) (b+8) 8*Mpoly_p1 (b+18) (b+8) 8*Fpoly (b+18) (b+8) 4 1 8*(15*(b+18)+180):=by
 have h:=Gu a (p:=Jb) (by decide);dsimp only[Jb]at h;simp only[G7,Gb,Oj,G8,Iq,If,Ig,Gh,G9,Gc]at h;exact h
def Ui:P4:=
 let t0:=(Gf (Gi [[[[2]]]] (Gf [[[[0,1]]]] [[[[],[1]]]])) [[[],[[1]]]])
 let t1:=(Gf (Gf [[[[0,1]]]] (Gi [[[[2]]]] [[[[],[1]]]])) [[[],[[1]]]])
 let t2:=(Gf (Gf (Gf (Gi [[[[2]]]] [[[[0,1]]]]) [[[[],[1]]]]) [[[],[[1]]]]) [[],[[[1]]]])
 let t3:=(Gf (Gf (Gf (Gi [[[[4]]]] [[[[0,1]]]]) (Gi [[[[5]]]] [[[[],[1]]]])) (Gi [[[[3]]]] [[[],[[1]]]])) [[],[[[1]]]])
 (Ox (Gi (Gi (Gi (Gi (Gf t0 [[[[1]]]]) t1) (Gf t2 [[[[1]]]])) (Gf t2 [[[[3]]]])) (Gf t3 [[[[2]]]])) (Gi (Gi (Gi (Ox t0 [[[[1]]]]) (Gf t1 [[[[1]]]])) (Gf t3 [[[[1]]]])) (Vt (Gf t2 [[[[2]]]]) 2)))
lemma A9 (a s:ℤ)(u v:ℤ)(b:0<=a)(c:0<=s)(d:0<=u)(e:0<=v):0<=(2*(a+s)+u+1)*(a+2*s+u)*(2*a+s+u+v+1)*(2*a+s+u+v+3)*(4*a+5*s+3*u+v+2)-(2*(a+s)+u-1)*(a+2*s+u+1)*(4*a+5*s+3*u+v+1)*(2*a+s+u+v+2)^2:=by
 have h:=Um b c d e (p:=Ui) (by decide);dsimp only[Ui]at h;simp only[X0,Av,Y9,Yg,Kx,Aw,Ax,Ay,Az]at h;exact h
def S4:P3:=
 let t0:=(G3 (G2 [[[2]]] [[[0,1]]]) [[[],[1]]])
 let t1:=(G3 t0 [[],[[1]]])
 (G5 (G2 (G2 (G2 (G3 [[[0,1]]] [[[2]]]) (G3 (G3 [[[0,1]]] [[[],[1]]]) [[[1]]])) (G3 t1 [[[2]]])) (G3 (G3 (G3 (G2 [[[4]]] [[[0,1]]]) [[[],[1]]]) [[],[[1]]]) [[[3]]])) (G2 (G2 (G5 (J2 (G3 t0 [[[1]]]) 2) [[[1]]]) (G3 [[[0,1]]] [[[1]]])) (G3 t1 [[[3]]])))
lemma Yk (b u v:ℤ)(a:0<=b)(c:0<=u)(d:0<=v):0<=(b+2)*(b+u+1)*(2*b+u+v+2)*(4*b+u+v+3)-((2*b+u+1)^2-1)*(b+1)*(2*b+u+v+3):=by
 have h:=Vr a c d (p:=S4) (by decide);dsimp only[S4]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
def Vb:P2:=
 let t0:=(V (J [[0,1]] [[4]]) [[1]])
 let t1:=(J (J [[0,1]] [[],[1]]) [[5]])
 let t2:=(J t1 [[0]])
 let t3:=(J t1 [[1]])
 let t4:=(I [[2]] (V (I [[2]] (J [[0,1]] [[4]])) [[1]]))
 (V (I (J (I t0 t2) (I (V t1 [[1]]) (J t1 [[2]]))) (J (I (I [[3]] (G6 t0 2)) t3) t4)) (I (V (G6 (J [[0,1]] [[4]]) 2) [[1]]) (I (I t4 t2) t3)))
lemma Kg (u v:ℤ)(a:0<=u)(b:0<=v):0<=(((u+4)-1)*((u+v+5)+0)+((u+v+5)-1)*((u+v+5)+2))*(3*((u+4)-1)^2*((u+v+5)+1)+2*(2*(u+4)-1))-((u+4)^2-1)*(2*(2*(u+4)-1)*((u+v+5)+0)*((u+v+5)+1)):=by
 have h:=Io a b (p:=Vb) (by decide);dsimp only[Vb]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Vc:P2:=
 let t0:=(V (J [[0,1]] [[3]]) [[1]])
 let t1:=(J (J [[0,1]] [[],[1]]) [[6]])
 let t2:=(J t1 [[(-1)]])
 let t3:=(J t1 [[2]])
 let t4:=(V (I [[2]] (J [[0,1]] [[3]])) [[1]])
 (V (I (J (I t0 t2) (I (V t1 [[2]]) (J t1 [[3]]))) (J (I (I [[3]] (G6 t0 2)) t3) (I [[8]] t4))) (I (V (G6 (J [[0,1]] [[4]]) 2) [[1]]) (I (I (I [[2]] t4) t2) t3)))
lemma Kh (u v:ℤ)(a:0<=u)(b:0<=v):0<=(((u+3)-1)*((u+v+6)+-1)+((u+v+6)-2)*((u+v+6)+3))*(3*((u+3)-1)^2*((u+v+6)+2)+8*(2*(u+3)-1))-((u+4)^2-1)*(2*(2*(u+3)-1)*((u+v+6)+-1)*((u+v+6)+2)):=by
 have h:=Io a b (p:=Vc) (by decide);dsimp only[Vc]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Vd:P3:=
 let t0:=(G3 (G3 [[[0,1]]] [[[],[1]]]) [[[2]]])
 let t1:=(G3 (G2 [[[2]]] [[[0,1]]]) [[[],[1]]])
 let t2:=(G3 t1 [[],[[1]]])
 let t3:=(G3 t2 [[[6]]])
 let t4:=(G3 (G3 (G2 [[[4]]] [[[0,1]]]) [[[],[1]]]) [[],[[1]]])
 let t5:=(G3 t4 [[[11]]])
 let t6:=(G2 [[[2]]] (G3 (G3 (G2 [[[2]]] [[[0,1]]]) (G2 [[[2]]] [[[],[1]]])) [[[5]]]))
 (G5 (G2 (G3 (G2 t0 t3) (G2 (G3 t2 [[[5]]]) (G3 t4 [[[12]]]))) (G3 (G2 (G2 [[[3]]] (J2 t0 2)) t5) (G2 t6 (J2 (G3 [[[0,1]]] [[[3]]]) 2)))) (G2 (G5 (J2 (G3 t1 [[[5]]]) 2) [[[1]]]) (G2 (G2 t6 t3) t5)))
lemma Ki (a u v:ℤ)(b:0<=a)(c:0<=u)(d:0<=v):0<=((a+u+2)*(2*a+u+v+6)+(2*a+u+v+5)*(4*a+u+v+12))*(3*(a+u+2)^2*(4*a+u+v+11)+2*(2*a+2*u+5)*(a+3)^2)-((2*a+u+5)^2-1)*(2*(2*a+2*u+5)*(2*a+u+v+6)*(4*a+u+v+11)):=by
 have h:=Vr b c d (p:=Vd) (by decide);dsimp only[Vd]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
def Ve:P3:=
 let t0:=(G3 (G2 [[[2]]] [[[0,1]]]) [[[],[1]]])
 let t1:=(J2 (G3 [[[0,1]]] [[[4]]]) 2)
 (G5 (G2 (G2 (G3 (G2 (G3 [[[],[1]]] [[[1]]]) (G3 t0 [[[10]]])) (G2 (G3 (G3 (G3 [[[0,1]]] [[[],[1]]]) [[],[[1]]]) [[[5]]]) (G3 [[[],[1]]] [[[2]]]))) t1) (G3 [[[],[1]]] [[[3]]])) (G2 (G2 (G5 t1 [[[1]]]) (J2 (G3 [[[],[1]]] [[[2]]]) 2)) (G3 t0 [[[9]]])))
lemma Kj (b a v:ℤ)(c:0<=b)(d:0<=a)(e:0<=v):0<=((a+1)*(2*b+a+10)+(b+a+v+5)*(a+2))*(b+4)^2*(a+3)-((b+4)^2-1)*(a+2)^2*(2*b+a+9):=by
 have h:=Vr c d e (p:=Ve) (by decide);dsimp only[Ve]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
def Vx:P4:=
 let t0:=(Gf (Gf [[[[],[1]]]] [[[],[[1]]]]) [[[[3]]]])
 let t1:=(Ox (Gf (Gi [[[[2]]]] [[[[0,1]]]]) t0) [[[[1]]]])
 let t2:=(Gi [[[[2]]]] (Gf [[[[],[1]]]] [[[[1]]]]))
 let t3:=(Gf (Gf (Gf [[[[0,1]]]] [[[],[[1]]]]) [[],[[[1]]]]) [[[[2]]]])
 let t4:=(Ox (Gf t2 t3) [[[[1]]]])
 let t5:=(Gi (Gi (Vt [[[[0,1]]]] 2) t4) t3)
 let t6:=(Gi (Gi (Vt (Gf [[[[],[1]]]] [[[[1]]]]) 2) t1) t0)
 (Ox (Gf (Gi (Gi (Gf t1 t4) (Gi t0 t3)) (Gf t5 t6)) (Gi (Gi (Gi t1 t4) (Vt t0 2)) (Vt t3 2))) (Gi (Gf (Gi (Gi [[[[2]]]] [[[[0,1]]]]) t3) (Gi t2 t0)) (Gf (Gi t5 (Gf t0 [[[[1]]]])) (Gi t6 (Gf t3 [[[[1]]]])))))
lemma X7 (a b:ℤ)(u v:ℤ)(d:0<=a)(c:0<=b)(e:0<=u)(f:0<=v):0<=((2*a+(b+u+3)-1)+(2*(b+1)+(a+u+v+2)-1))*((b+u+3)*(a+u+v+2))*(a^2*(2*(b+1)+(a+u+v+2)-1)*(a+u+v+2)+(b+1)^2*(2*a+(b+u+3)-1)*(b+u+3))+(2*a+(b+u+3)-1)*(2*(b+1)+(a+u+v+2)-1)*(b+u+3)^2*(a+u+v+2)^2-(2*a*(a+u+v+2)+2*(b+1)*(b+u+3))*(a^2*(2*(b+1)+(a+u+v+2)-1)*(a+u+v+2)*((b+u+3)+1)+(b+1)^2*(2*a+(b+u+3)-1)*(b+u+3)*((a+u+v+2)+1)):=by
 have h:=Um d c e f (p:=Vx) (by decide);dsimp only[Vx]at h;simp only[X0,Av,Y9,Yg,Kx,Aw,Ax,Ay,Az]at h;exact h
def Vf:P4:=
 let t0:=(Ox (Gf (Gi [[[[2]]]] [[[[0,1]]]]) (Gf [[[[],[1]]]] [[[[3]]]])) [[[[1]]]])
 let t1:=(Gf (Gf [[[[],[1]]]] [[[],[[1]]]]) [[[[2]]]])
 let t2:=(Gi [[[[2]]]] t1)
 let t3:=(Gf (Gf (Gf [[[[0,1]]]] [[[],[[1]]]]) [[],[[[1]]]]) [[[[2]]]])
 let t4:=(Ox (Gf t2 t3) [[[[1]]]])
 let t5:=(Gi (Gi (Vt [[[[0,1]]]] 2) t4) t3)
 let t6:=(Gi (Gi (Vt t1 2) t0) (Gf [[[[],[1]]]] [[[[3]]]]))
 (Ox (Gf (Gi (Gi (Gf t0 t4) (Gi (Gf [[[[],[1]]]] [[[[3]]]]) t3)) (Gf t5 t6)) (Gi (Gi (Gi t0 t4) (Vt (Gf [[[[],[1]]]] [[[[3]]]]) 2)) (Vt t3 2))) (Gi (Gf (Gi (Gi [[[[2]]]] [[[[0,1]]]]) t3) (Gi t2 (Gf [[[[],[1]]]] [[[[3]]]]))) (Gf (Gi t5 (Gf (Gf [[[[],[1]]]] [[[[3]]]]) [[[[1]]]])) (Gi t6 (Gf t3 [[[[1]]]])))))
lemma Kk (a b:ℤ)(s1 v:ℤ)(e:0<=a)(c:0<=b)(d:0<=s1)(f:0<=v):0<=((2*a+(b+3)-1)+(2*(b+s1+2)+(a+s1+v+2)-1))*((b+3)*(a+s1+v+2))*(a^2*(2*(b+s1+2)+(a+s1+v+2)-1)*(a+s1+v+2)+(b+s1+2)^2*(2*a+(b+3)-1)*(b+3))+(2*a+(b+3)-1)*(2*(b+s1+2)+(a+s1+v+2)-1)*(b+3)^2*(a+s1+v+2)^2-(2*a*(a+s1+v+2)+2*(b+s1+2)*(b+3))*(a^2*(2*(b+s1+2)+(a+s1+v+2)-1)*(a+s1+v+2)*((b+3)+1)+(b+s1+2)^2*(2*a+(b+3)-1)*(b+3)*((a+s1+v+2)+1)):=by
 have h:=Um e c d f (p:=Vf) (by decide);dsimp only[Vf]at h;simp only[X0,Av,Y9,Yg,Kx,Aw,Ax,Ay,Az]at h;exact h
def Uj:P1:=
 let t0:=(W [3] (G0 [0,1] [6]))
 let t1:=(G0 t0 [14])
 let t2:=(W [5] (G0 [0,1] [10]))
 let t3:=(Gp (G0 t0 [8]) 2)
 (Z (G0 (W (W [96] t1) t2) (W (W [10] t3) t2)) (W (W [16] t3) t1))
lemma Aa (x:ℤ)(a:0<=x):0<=96*(3*(x+6)+14)*(5*(x+10))+10*(3*(x+6)+8)^2*(5*(x+10))-16*(3*(x+6)+8)^2*(3*(x+6)+14):=by
 have h:=Gu a (p:=Uj) (by decide);dsimp only[Uj]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Vg:P2:=
 let t0:=(J (I [[3]] [[0,1]]) [[],[1]])
 let t1:=(J (I [[2]] [[0,1]]) [[],[1]])
 let t2:=(G6 (J t0 [[6]]) 2)
 (V (I (I (I (G6 (J [[0,1]] [[3]]) 2) (J t0 [[4]])) (J (I (J t1 [[3]]) (J t1 [[4]])) (I [[2]] (J [[0,1]] [[1]])))) t2) (I (I (I (I (J t0 [[5]]) (J t0 [[7]])) (V t2 [[15]])) (J [[0,1]] [[2]])) (J (J (I [[7]] [[0,1]]) (I [[2]] [[],[1]])) [[9]])))
lemma Kl (a u:ℤ)(b:0<=a)(c:0<=u):0<=(a+3)^2*(3*a+u+4)*((2*a+u+3)*(2*a+u+4)+2*(a+1))*(3*a+u+6)^2-(3*a+u+5)*(3*a+u+7)*((3*a+u+6)^2-15)*(a+2)*(7*a+2*u+9):=by
 have h:=Io b c (p:=Vg) (by decide);dsimp only[Vg]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Jw:P1:=
 let t0:=(Z (G0 [0,1] [4]) [1])
 let t1:=(W [2] (G0 [0,1] [4]))
 let t2:=(Z (G0 t1 [1]) [2])
 let t3:=(G0 (G0 [0,1] [4]) [2])
 let t4:=(Gp t3 2)
 let t5:=(G0 (G0 t1 (G0 [0,1] [4])) [6])
 (Z (W (W (W (G0 (W t0 t2) (W (W (G0 [0,1] [4]) (G0 [1] [2])) t0)) (G0 (W t0 t3) (W [4] [1]))) t4) t5) (W (W (W (G0 (G0 [0,1] [4]) [1]) (G0 (G0 [0,1] [4]) [3])) (Z (W (Z t4 [15]) t5) (W [5] t4))) (W t1 t2)))
lemma Sw (u:ℤ)(a:0<=u):0<=(((u+4)-1)*(2*(u+4)+1-2)+(u+4)*(1+2)*((u+4)-1))*(((u+4)-1)*((u+4)+2)+4*1)*((u+4)+2)^2*(2*(u+4)+(u+4)+6)-((u+4)+1)*((u+4)+3)*((((u+4)+2)^2-15)*(2*(u+4)+(u+4)+6)-5*((u+4)+2)^2)*(2*(u+4)*(2*(u+4)+1-2)):=by
 have h:=Gu a (p:=Jw) (by decide);dsimp only[Jw]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Jx:P2:=
 let t0:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[3]])
 let t1:=(V t0 [[1]])
 let t2:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[4]])
 let t3:=(I [[2]] t2)
 let t4:=(V (J t3 (J [[0,1]] [[2]])) [[2]])
 let t5:=(G6 (J t2 [[2]]) 2)
 let t6:=(J (J t3 t0) [[6]])
 (V (I (I (I (J (I t1 t4) (I (I t0 (J (J [[0,1]] [[2]]) [[2]])) (V t2 [[1]]))) (J (I t1 (J t0 [[2]])) (I [[4]] (J [[0,1]] [[2]])))) t5) t6) (I (I (I (J t2 [[1]]) (J t2 [[3]])) (V (I (V t5 [[15]]) t6) (I [[5]] t5))) (I (I [[2]] t0) t4)))
lemma Sx (a u:ℤ)(b:0<=a)(c:0<=u):0<=(((2*a+u+3)-1)*(2*(3*a+u+4)+(a+2)-2)+(2*a+u+3)*((a+2)+2)*((3*a+u+4)-1))*(((2*a+u+3)-1)*((2*a+u+3)+2)+4*(a+2))*((3*a+u+4)+2)^2*(2*(3*a+u+4)+(2*a+u+3)+6)-((3*a+u+4)+1)*((3*a+u+4)+3)*((((3*a+u+4)+2)^2-15)*(2*(3*a+u+4)+(2*a+u+3)+6)-5*((3*a+u+4)+2)^2)*(2*(2*a+u+3)*(2*(3*a+u+4)+(a+2)-2)):=by
 have h:=Io b c (p:=Jx) (by decide);dsimp only[Jx]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Jy:P4:=
 let t0:=(Gf (Gf (Gi [[[[9]]]] [[[[0,1]]]]) [[[[],[1]]]]) [[[[13]]]])
 let t1:=(Gf (Gi [[[[3]]]] [[[[0,1]]]]) [[[[],[1]]]])
 (Ox (Gi (Gi (Gi (Gf (Gi [[[[12]]]] [[],[[[1]]]]) (Gi (Gf t0 [[[[12]]]]) [[[],[[1]]]])) (Gf (Gi [[[[8]]]] [[],[[[1]]]]) (Gi (Gf t0 [[[[8]]]]) [[[],[[1]]]]))) (Gf t1 [[[[7]]]])) (Gf (Gf (Gi [[[[7]]]] [[[[0,1]]]]) [[[[],[1]]]]) [[[[17]]]])) (Gi (Gi (Gi (Gi [[[[2]]]] (Gf (Gi [[[[4]]]] [[],[[[1]]]]) (Gi (Gf t0 [[[[4]]]]) [[[],[[1]]]]))) (Gf (Gi [[[[16]]]] [[],[[[1]]]]) (Gi (Gf (Gi [[[[3]]]] t0) [[[[16]]]]) [[[],[[1]]]]))) (Gf t1 [[[[11]]]])) (Gf [[[[0,1]]]] [[[[3]]]])))
lemma Sy (a x:ℤ)(u v:ℤ)(b:0<=a)(c:0<=x)(d:0<=u)(e:0<=v):0<=(12*v+((9*a+x+13)+12)*u)*(8*v+((9*a+x+13)+8)*u)*(3*a+x+7)*(7*a+x+17)-2*(4*v+((9*a+x+13)+4)*u)*(16*v+(3*(9*a+x+13)+16)*u)*(3*a+x+11)*(a+3):=by
 have h:=Um b c d e (p:=Jy) (by decide);dsimp only[Jy]at h;simp only[X0,Av,Y9,Kx,Aw,Ax,Ay,Az]at h;exact h
lemma Sz (b x:ℤ)(u v:ℤ)(c:0<=b)(d:0<=x)(e:0<=u)(f:0<=v)(g:u+v=9*b+x+13):0<=(9*b+x+13)^4*(((5*((6*b+2*x+14)+(u+4))+216)*((4*b+8)+4)*((u+4)+4)*((6*b+2*x+14)+2*(4*b+8))*(((6*b+2*x+14)+(u+4))-(4*b+8)+4)*(3*(u+4)+2*(6*b+2*x+14)-2*(4*b+8))-4*(((6*b+2*x+14)+(u+4))+16)*(6*b+2*x+14)*((6*b+2*x+14)+(4*b+8))*((u+4)+4)*(((6*b+2*x+14)+(u+4))-(4*b+8)+4)*(3*(u+4)+2*(6*b+2*x+14)-2*(4*b+8))-4*(((6*b+2*x+14)+(u+4))+16)*(u+4)*(2*(u+4)+(6*b+2*x+14)-(4*b+8))*((4*b+8)+4)*((u+4)+4)*((6*b+2*x+14)+2*(4*b+8))+((6*b+2*x+14)+(u+4))*((6*b+2*x+14)-(4*b+8))*(((u+4)+8)*((u+4)+4)*(6*b+2*x+14)*(((6*b+2*x+14)+2*(4*b+8))+4)-((6*b+2*x+14)+8)*(u+4)*(3*(u+4)+4)*((4*b+8)+4))*(((6*b+2*x+14)+(u+4))-(4*b+8)+4))):=by
 refine Gl (a:=8*e4 b x u v [[[],[],[],[],[[218925612,429967089,323696376,112060037,15530292,168363,74088,40095],[52146720,69869661,29630767,3939178,913510,680505,121419],[3096051,2931191,2510306,2287770,969387,138735],[297909,1007662,1145040,508442,76611],[100674,202387,121390,22485],[11682,13325,3561],[543,285],[9]]],[[],[],[],[[588898476,1130650164,866730504,337590984,70862396,8118372,550800,23328],[183085860,287600232,179631292,58876240,11525468,1392264,78084],[20653476,29532752,18765672,6811728,1334420,101376],[1756564,3157016,2192344,647320,65124],[222340,345020,159984,22144],[19772,18720,3980],[812,352],[12]]],[[],[],[[528970704,927846684,650125328,233532780,46241200,5079060,278640,2916],[189022368,286343620,173233292,53571320,8784008,663876,11340],[25410020,34990436,19317448,5157368,600532,17316],[2103636,2949208,1462192,275128,13164],[175576,208692,67656,5260],[11528,8196,1092],[372,108],[4]]],[[],[[195606096,298047216,178861728,54477216,9087056,810864,29376],[76256880,102980976,54102752,13843680,1716656,82608],[10983312,13444832,6159616,1219168,84272],[863136,990816,359776,39200],[54768,48944,9184],[2544,1072],[48]]],[[[25640832,32086784,15413760,3662080,441984,21504],[10572032,11832960,4819584,850816,55936],[1526400,1518592,492416,49664],[103040,88192,17664],[4608,2560],[128]]]]) (mul_nonneg (by positivity) (Um c d e f (by decide))) ?_;have h:v=(9*b+x+13)-u:=by linarith
 dsimp only[e4,e3,e2,e1];rw[h];ring
def Jh:P1:=
 let t0:=(G0 (W [4] (G0 [0,1] [4])) [5])
 (Z (G0 (W (W [70] (G0 [0,1] [5])) (G0 [0,1] [7])) (W [28] t0)) (W (W [15] (G0 [0,1] [8])) t0))
lemma S5 (a:ℤ)(b:0<=a):0<=70*(a+5)*(a+7)+28*(4*(a+4)+5)-15*(a+8)*(4*(a+4)+5):=by
 have h:=Gu b (p:=Jh) (by decide);dsimp only[Jh]at h;simp only[G7,Gb,G8,G9,Gc]at h;exact h
def Ji:P2:=
 let t0:=(J (I [[2]] (J [[0,1]] [[4]])) [[],[1]])
 let t1:=(V (I [[6]] (J [[0,1]] [[4]])) t0)
 let t2:=(J (J t0 t1) [[21]])
 (V (I (I [[210]] t1) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[225]] t1) (I [[56]] (V (I [[15]] (J [[0,1]] [[4]])) (I [[3]] t0))))))
lemma S6 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=2*(a+4)):0<=(2*(a+4))^1*(210*(6*(a+4)-(2*(a+4)+u))*(15*((a+4)+1)*((a+4)+3)+2*((2*(a+4)+u)+(6*(a+4)-(2*(a+4)+u))+21))-((a+4)+4)*((2*(a+4)+u)+(6*(a+4)-(2*(a+4)+u))+21)*(225*(6*(a+4)-(2*(a+4)+u))+56*(15*(a+4)-3*(2*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [2] (G0 [0,1] [4]))) (p:=Ji) (d:=1) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Ji];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Jj:P2:=
 let t0:=(I [[2]] (J [[0,1]] [[4]]))
 let t1:=(J (I [[4]] (J [[0,1]] [[4]])) [[],[1]])
 let t2:=(J (J t1 t0) [[21]])
 (V (I (I [[210]] t0) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[225]] t0) (I [[56]] (V (I [[15]] (J [[0,1]] [[4]])) (I [[3]] t1))))))
lemma S7 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=1*(a+4)):0<=(1*(a+4))^2*(210*(2*(a+4))*(15*((a+4)+1)*((a+4)+3)+2*((4*(a+4)+u)+(2*(a+4))+21))-((a+4)+4)*((4*(a+4)+u)+(2*(a+4))+21)*(225*(2*(a+4))+56*(15*(a+4)-3*(4*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [1] (G0 [0,1] [4]))) (p:=Jj) (d:=2) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jj];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Jk:P2:=
 let t0:=(I [[6]] (J [[0,1]] [[4]]))
 let t1:=(J (I [[2]] (J [[0,1]] [[4]])) [[],[1]])
 let t2:=(J (J t1 t0) [[21]])
 (V (I (I [[210]] t0) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[225]] t0) (I [[56]] (V (I [[15]] (J [[0,1]] [[4]])) (I [[3]] t1))))))
lemma S8 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=3*(a+4)):0<=(3*(a+4))^2*(210*(6*(a+4))*(15*((a+4)+1)*((a+4)+3)+2*((2*(a+4)+u)+(6*(a+4))+21))-((a+4)+4)*((2*(a+4)+u)+(6*(a+4))+21)*(225*(6*(a+4))+56*(15*(a+4)-3*(2*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [3] (G0 [0,1] [4]))) (p:=Jk) (d:=2) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jk];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Jl:P2:=
 let t0:=(J (I [[2]] (J [[0,1]] [[4]])) [[],[1]])
 let t1:=(V (I [[6]] (J [[0,1]] [[4]])) t0)
 let t2:=(J (J t1 t0) [[21]])
 (V (I (I [[84]] t1) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[56]] t1) (I [[75]] t1))))
lemma S9 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=2*(a+4)):0<=(2*(a+4))^1*(84*(6*(a+4)-(2*(a+4)+u))*(15*((a+4)+1)*((a+4)+3)+2*((6*(a+4)-(2*(a+4)+u))+(2*(a+4)+u)+21))-((a+4)+4)*((6*(a+4)-(2*(a+4)+u))+(2*(a+4)+u)+21)*(56*(6*(a+4)-(2*(a+4)+u))+75*(6*(a+4)-(2*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [2] (G0 [0,1] [4]))) (p:=Jl) (d:=1) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jl];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Jm:P2:=
 let t0:=(I [[2]] (J [[0,1]] [[4]]))
 let t1:=(J (I [[4]] (J [[0,1]] [[4]])) [[],[1]])
 let t2:=(J (J t0 t1) [[21]])
 (V (I (I [[84]] t0) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[56]] t0) (I [[75]] (V (I [[6]] (J [[0,1]] [[4]])) t1)))))
lemma Sa (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=2*(a+4)):0<=(2*(a+4))^2*(84*(2*(a+4))*(15*((a+4)+1)*((a+4)+3)+2*((2*(a+4))+(4*(a+4)+u)+21))-((a+4)+4)*((2*(a+4))+(4*(a+4)+u)+21)*(56*(2*(a+4))+75*(6*(a+4)-(4*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [2] (G0 [0,1] [4]))) (p:=Jm) (d:=2) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jm];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Jn:P2:=
 let t0:=(I [[6]] (J [[0,1]] [[4]]))
 let t1:=(J (I [[2]] (J [[0,1]] [[4]])) [[],[1]])
 let t2:=(J (J t0 t1) [[21]])
 (V (I (I [[84]] t0) (J (I (I [[15]] (J (J [[0,1]] [[4]]) [[1]])) (J (J [[0,1]] [[4]]) [[3]])) (I [[2]] t2))) (I (I (J (J [[0,1]] [[4]]) [[4]]) t2) (J (I [[56]] t0) (I [[75]] (V t0 t1)))))
lemma Sb (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=4*(a+4)):0<=(4*(a+4))^2*(84*(6*(a+4))*(15*((a+4)+1)*((a+4)+3)+2*((6*(a+4))+(2*(a+4)+u)+21))-((a+4)+4)*((6*(a+4))+(2*(a+4)+u)+21)*(56*(6*(a+4))+75*(6*(a+4)-(2*(a+4)+u)))):=by
 refine Gl (Gg (L:=(W [4] (G0 [0,1] [4]))) (p:=Jn) (d:=2) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jn];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Ga,Gw,Gx]
def Vh:P2:=
 let t0:=(J (J [[0,1]] [[4]]) (I [[2]] [[],[1]]))
 let t1:=(G6 (J [[0,1]] [[6]]) 2)
 (V (I (I (I (I (J (I (I (J [[0,1]] [[5]]) (J [[0,1]] [[6]])) [[],[1]]) (I (J (I [[2]] [[0,1]]) [[9]]) t0)) (J [[0,1]] [[4]])) (J [[0,1]] [[3]])) (J (J [[0,1]] [[5]]) (I [[2]] [[],[1]]))) t1) (I (I (I (I (G6 (J [[0,1]] [[5]]) 3) (J [[0,1]] [[7]])) (V t1 [[15]])) t0) (J [[],[1]] [[1]])))
lemma Km (a s:ℤ)(b:0<=a)(c:0<=s):0<=((a+5)*(a+6)*s+(2*a+9)*(a+4+2*s))*(a+4)*(a+3)*(a+5+2*s)*(a+6)^2-(a+5)^3*(a+7)*((a+6)^2-15)*(a+4+2*s)*(s+1):=by
 have h:=Io b c (p:=Vh) (by decide);dsimp only[Vh]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Od:P1:=
 let t0:=(G0 (W [2] [0,1]) [15])
 (Z (W (W [24] (G0 (W [24] (G0 [0,1] [7])) (W [10] t0))) (W [36] (G0 [0,1] [18]))) (W (W [875] (Z (W [21] (G0 [0,1] [18])) [180])) t0))
lemma An (u:ℤ)(a:0<=u):0<=24*(24*(u+7)+10*(2*u+15))*(36*(u+18))-875*(21*(u+18)-180)*(2*u+15):=by
 have h:=Gu a (p:=Od) (by decide);dsimp only[Od]at h;simp only[G7,Gb,G8,G9,Gc]at h;exact h
def Oe:P1:=
 let t0:=(G0 (W [4] [0,1]) [19])
 let t1:=(Gp (G0 [0,1] [7]) 2)
 (Z (W (W (W (G0 (W [2] [0,1]) [10]) [3]) (G0 (W (W (W (G0 [0,1] [4]) (G0 [0,1] [3])) (G0 [0,1] [5])) (G0 (W [2] [0,1]) [9])) (W (G0 (W [2] [0,1]) [12]) t0))) t1) (W (W (W (Gp (G0 [0,1] [6]) 3) (G0 [0,1] [8])) (Z t1 [15])) t0))
lemma Ux (u:ℤ)(a:0<=u):0<=(2*u+10)*3*((u+4)*(u+3)*(u+5)*(2*u+9)+(2*u+12)*(4*u+19))*(u+7)^2-(u+6)^3*(u+8)*((u+7)^2-15)*(4*u+19):=by
 have h:=Gu a (p:=Oe) (by decide);dsimp only[Oe]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Of:P2:=
 let t0:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[7]])
 let t1:=(J (J (I [[2]] [[0,1]]) [[],[1]]) [[5]])
 let t2:=(J t0 t1)
 let t3:=(V (I [[4]] t0) (J [[0,1]] [[2]]))
 let t4:=(G6 (J t0 [[2]]) 2)
 (V (I (I (I (J t2 [[1]]) (J (J [[0,1]] [[2]]) [[2]])) (J (I (I (I t1 (V t1 [[1]])) (J t1 [[1]])) (V (I [[2]] t0) (J [[0,1]] [[2]]))) (I (I (J [[0,1]] [[2]]) (J t2 [[3]])) t3))) t4) (I (I (I (G6 (J t0 [[1]]) 3) (J t0 [[3]])) (V t4 [[15]])) t3))
lemma Uy (a u:ℤ)(b:0<=a)(c:0<=u):0<=((3*a+u+7)+(2*a+u+5)+1)*((a+2)+2)*((2*a+u+5)*((2*a+u+5)-1)*((2*a+u+5)+1)*(2*(3*a+u+7)-(a+2))+(a+2)*((3*a+u+7)+(2*a+u+5)+3)*(4*(3*a+u+7)-(a+2)))*((3*a+u+7)+2)^2-((3*a+u+7)+1)^3*((3*a+u+7)+3)*(((3*a+u+7)+2)^2-15)*(4*(3*a+u+7)-(a+2)):=by
 have h:=Io b c (p:=Of) (by decide);dsimp only[Of]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Vi:P1:=
 let t0:=(Gp (G0 [0,1] [6]) 2)
 (Z (W (W (G0 [0,1] [4]) (G0 (G0 (Gp (G0 [0,1] [4]) 2) (W [3] (G0 [0,1] [4]))) [4])) t0) (W (Gp (G0 [0,1] [5]) 3) (Z t0 [15])))
lemma Kn (a:ℤ)(b:0<=a):0<=(a+4)*((a+4)^2+3*(a+4)+4)*(a+6)^2-(a+5)^3*((a+6)^2-15):=by
 have h:=Gu b (p:=Vi) (by decide);dsimp only[Vi]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Vj:P1:=
 let t0:=(Gp (G0 [0,1] [6]) 2)
 (Z (W (W (W (G0 [0,1] [3]) (G0 [0,1] [8])) (G0 (W (W [5] (G0 [0,1] [5])) (G0 [0,1] [6])) [24])) t0) (W (W (W [5] (Gp (G0 [0,1] [5]) 3)) (G0 [0,1] [7])) (Z t0 [15])))
lemma Ko (a:ℤ)(b:0<=a):0<=(a+3)*(a+8)*(5*(a+5)*(a+6)+24)*(a+6)^2-5*(a+5)^3*(a+7)*((a+6)^2-15):=by
 have h:=Gu b (p:=Vj) (by decide);dsimp only[Vj]at h;simp only[G7,Gb,G8,Gh,G9,Gc]at h;exact h
def Jz:P3:=
 let t0:=(G2 [[[3]]] (G3 [[[0,1]]] [[[2]]]))
 let t1:=(G3 t0 [[[],[1]]])
 let t2:=(G2 [[[2]]] (G3 [[[0,1]]] [[[2]]]))
 let t3:=(G3 (G3 t2 [[[],[1]]]) [[],[[1]]])
 let t4:=(G3 t0 t3)
 let t5:=(G3 (G2 (G3 (G3 [[[0,1]]] [[[2]]]) t1) t4) (G2 [[[21]]] (G3 [[[0,1]]] [[[2]]])))
 let t6:=(G3 t2 t1)
 (G5 (G2 (G2 (G3 (G2 [[[1000]]] t5) (G2 (G2 (G2 [[[225]]] (G3 [[[0,1]]] [[[2]]])) (G3 t6 [[[2]]])) (G3 t6 [[[4]]]))) (G3 t3 [[[3]]])) (G3 t0 (G2 [[[2]]] t3))) (G2 (G2 (G2 [[[672]]] (G5 (G3 (J2 (G3 [[[0,1]]] [[[2]]]) 2) (G3 [[[0,1]]] [[[2]]])) [[[1]]])) t4) t5))
lemma U0 (a w r:ℤ)(b:0<=a)(c:0<=w)(d:0<=r):0<=(1000*(((a+2)+(3*(a+2)+w))*(3*(a+2)+(2*(a+2)+w+r))+21*(a+2))+225*(a+2)*((2*(a+2)+(3*(a+2)+w))+2)*((2*(a+2)+(3*(a+2)+w))+4))*((2*(a+2)+w+r)+3)*(3*(a+2)+2*(2*(a+2)+w+r))-672*((a+2)^2+(a+2)-1)*(3*(a+2)+(2*(a+2)+w+r))*(((a+2)+(3*(a+2)+w))*(3*(a+2)+(2*(a+2)+w+r))+21*(a+2)):=by
 have h:=Vr b c d (p:=Jz) (by decide);dsimp only[Jz]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
lemma U3 (b r:ℤ)(u v:ℤ)(c:0<=b)(d:0<=r)(e:0<=u)(f:0<=v)(g:u+v=2*b+4):0<=(2*b+4)^5*((1000*(((b+2)+((b+2)+u))*((b+2)*((b+2)+u)+(2*(b+2)^2+r))+7*(b+2)*((b+2)+u))+75*(b+2)*((b+2)+u)*((2*(b+2)+((b+2)+u))+2)*((2*(b+2)+((b+2)+u))+4))*((2*(b+2)^2+r)+((b+2)+u))*((b+2)*((b+2)+u)+2*(2*(b+2)^2+r))-224*((b+2)^2+(b+2)-1)*((b+2)+u)*((b+2)*((b+2)+u)+(2*(b+2)^2+r))*(((b+2)+((b+2)+u))*((b+2)*((b+2)+u)+(2*(b+2)^2+r))+7*(b+2)*((b+2)+u))):=by
 refine Gl (a:=e4 b r u v [[[],[],[],[],[],[[122124800,383252800,513737280,381810800,170447200,46063500,7139300,539665,11550],[22552320,52228800,48938544,23534976,6037848,762948,34995],[1184640,1700880,846648,163308,8562],[16000,8000]]],[[],[],[],[],[[429354240,1353890240,1825677568,1367191440,616532720,169015780,26789160,2113799,51910],[85113600,196647680,183459440,87530336,22121944,2710312,115087],[4845120,6903440,3387384,632364,29446],[72000,36000]]],[[],[],[],[[598092800,1897598080,2577116800,1946138976,886495040,246101240,39669160,3212730,83868],[126515200,292040960,271709280,128832832,32128528,3817344,148294],[7797760,11037920,5345872,966312,39068],[128000,64000]]],[[],[],[[410401280,1311167360,1794292736,1366347296,628122080,176131400,28701680,2351678,62108],[92267520,213157760,198148704,93568768,23076496,2662632,93494],[6149760,8663520,4150992,728232,24948],[112000,56000]]],[[],[[137802240,443526720,611704128,469602096,217659360,61513020,10086420,827109,21318],[32835840,76061760,70794608,33373504,8161944,916540,28679],[2363520,3322640,1580664,270444,7666],[48000,24000]]],[[[17957120,58244800,80975104,62669136,29274800,8328980,1370440,111627,2718],[4522240,10526080,9834288,4642208,1129880,123888,3387],[351040,494480,234808,39468,902],[8000,4000]]]]) (Um c d e f (by decide)) ?_;have h:v=(2*b+4)-u:=by linarith
 dsimp only[e4,e3,e2,e1];rw[h];ring
def Jo:P2:=
 let t0:=(J (J (I [[4]] [[0,1]]) [[],[1]]) [[4]])
 let t1:=(J (J (J (I [[5]] [[0,1]]) [[],[1]]) [[5]]) t0)
 (V (I (I (I (J t1 [[1]]) (J (J [[0,1]] [[1]]) [[2]])) t0) (V t0 [[1]])) (I (I (I (J t0 [[1]]) (J t0 [[2]])) (J [[0,1]] [[1]])) (J t1 [[3]])))
lemma Sc (a u:ℤ)(b:0<=a)(c:0<=u):0<=((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(4*a+u+4)*((4*a+u+4)-1)-((4*a+u+4)+1)*((4*a+u+4)+2)*(a+1)*((5*a+u+5)+(4*a+u+4)+3):=by
 have h:=Io b c (p:=Jo) (by decide);dsimp only[Jo]at h;simp only[Gj,Gq,Gk,Ga,Gw,Gx]at h;exact h
def Jp:P3:=
 let t0:=(G3 (G3 (G2 [[[4]]] [[[0,1]]]) [[[],[1]]]) [[[4]]])
 let t1:=(G2 [[[2]]] (G3 [[],[[1]]] [[[1]]]))
 let t2:=(G3 t0 t1)
 (G5 (G2 (G2 t2 (G3 t2 [[[1]]])) (J2 (G5 (G3 t0 (G3 [[],[[1]]] [[[1]]])) (G3 [[[0,1]]] [[[1]]])) 2)) (G2 (G2 (G3 [[],[[1]]] [[[1]]]) (G3 [[],[[1]]] [[[2]]])) (J2 (G5 (G3 (G2 [[[2]]] t0) t1) (G3 [[[0,1]]] [[[1]]])) 2)))
lemma Sd (a u b:ℤ)(c:0<=a)(e:0<=u)(d:0<=b):0<=((4*a+u+4)+2*(b+1))*((4*a+u+4)+2*(b+1)+1)*((4*a+u+4)+(b+1)-(a+1))^2-(b+1)*(b+2)*(2*(4*a+u+4)+2*(b+1)-(a+1))^2:=by
 have h:=Vr c e d (p:=Jp) (by decide);dsimp only[Jp]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;exact h
def J5:P2:=
 let t0:=(J (J (I [[4]] [[0,1]]) [[],[1]]) [[4]])
 let t1:=(J (J (I [[5]] [[0,1]]) [[],[1]]) [[5]])
 let t2:=(V (I [[4]] t1) (J [[0,1]] [[1]]))
 let t3:=(J t1 t0)
 let t4:=(V (I [[2]] t1) (J [[0,1]] [[1]]))
 let t5:=(J t0 (I [[2]] [[1]]))
 let t6:=(G6 (J t1 [[2]]) 2)
 (V (I (I (J (I (I (I (J t0 [[1]]) (J t0 [[2]])) [[1]]) t2) (I (I (I (J t3 [[1]]) (J (J [[0,1]] [[1]]) [[2]])) t4) t5)) (J (I (I (I t0 (V t0 [[1]])) (J t5 [[1]])) t4) (I (I (I (J [[0,1]] [[1]]) (J t3 [[3]])) t2) (J [[1]] [[1]])))) t6) (I (I (I (I (I (I (G6 (J t1 [[1]]) 3) (J t1 [[3]])) (V t6 [[15]])) t5) (J [[1]] [[1]])) t2) t4))
lemma Rb (a u:ℤ)(b:0<=a)(c:0<=u):0<=(((4*a+u+4)+1)*((4*a+u+4)+2)*1*(4*(5*a+u+5)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(2*(5*a+u+5)-(a+1))*((4*a+u+4)+2*1))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*1)+1)*(2*(5*a+u+5)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(4*(5*a+u+5)-(a+1))*(1+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*1)*(1+1)*(4*(5*a+u+5)-(a+1))*(2*(5*a+u+5)-(a+1)):=by
 have h:=Io b c (p:=J5) (by decide);dsimp only[J5]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def J6:P2:=
 let t0:=(J (J (I [[4]] [[0,1]]) [[],[1]]) [[4]])
 let t1:=(J t0 (I [[2]] (J [[0,1]] [[1]])))
 let t2:=(J (J (I [[5]] [[0,1]]) [[],[1]]) [[5]])
 let t3:=(V (I [[4]] t2) (J [[0,1]] [[1]]))
 let t4:=(J t2 t0)
 let t5:=(V (I [[2]] t2) (J [[0,1]] [[1]]))
 let t6:=(J t0 (I [[2]] t1))
 let t7:=(J t1 [[1]])
 let t8:=(G6 (J t2 [[2]]) 2)
 (V (I (I (J (I (I (I (J t0 [[1]]) (J t0 [[2]])) t1) t3) (I (I (I (J t4 [[1]]) (J (J [[0,1]] [[1]]) [[2]])) t5) t6)) (J (I (I (I t0 (V t0 [[1]])) (J t6 [[1]])) t5) (I (I (I (J [[0,1]] [[1]]) (J t4 [[3]])) t3) t7))) t8) (I (I (I (I (I (I (G6 (J t2 [[1]]) 3) (J t2 [[3]])) (V t8 [[15]])) t6) t7) t3) t5))
lemma Rc (a u:ℤ)(b:0<=a)(c:0<=u):0<=(((4*a+u+4)+1)*((4*a+u+4)+2)*((4*a+u+4)+2*(a+1))*(4*(5*a+u+5)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(2*(5*a+u+5)-(a+1))*((4*a+u+4)+2*((4*a+u+4)+2*(a+1))))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*((4*a+u+4)+2*(a+1)))+1)*(2*(5*a+u+5)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(4*(5*a+u+5)-(a+1))*(((4*a+u+4)+2*(a+1))+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*((4*a+u+4)+2*(a+1)))*(((4*a+u+4)+2*(a+1))+1)*(4*(5*a+u+5)-(a+1))*(2*(5*a+u+5)-(a+1)):=by
 have h:=Io b c (p:=J6) (by decide);dsimp only[J6]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def J3:P2:=
 let t0:=(J (J (I [[4]] [[0,1]]) [[],[1]]) [[4]])
 let t1:=(I (J t0 [[1]]) (J t0 [[2]]))
 let t2:=(J (J (I [[5]] [[0,1]]) [[],[1]]) [[5]])
 let t3:=(V (I [[4]] t2) (J [[0,1]] [[1]]))
 let t4:=(J t2 t0)
 let t5:=(V (I [[2]] t2) (J [[0,1]] [[1]]))
 let t6:=(I (I (J t4 [[1]]) (J (J [[0,1]] [[1]]) [[2]])) t5)
 let t7:=(J t0 (I [[2]] [[1]]))
 let t8:=(I t0 (V t0 [[1]]))
 let t9:=(I (I (J [[0,1]] [[1]]) (J t4 [[3]])) t3)
 let t10:=(G6 (J t2 [[2]]) 2)
 let t11:=(I (I (G6 (J t2 [[1]]) 3) (J t2 [[3]])) (V t10 [[15]]))
 let t12:=(I [[2]] (J [[0,1]] [[1]]))
 let t13:=(J t0 t12)
 let t14:=(J t0 (I [[2]] t13))
 let t15:=(J t13 [[1]])
 let t16:=(V (V [[2]] t0) t12)
 let t17:=(J t0 (I [[2]] t16))
 let t18:=(J t16 [[1]])
 (V (J (I [[4]] (V (I (I (J (I (I t1 [[1]]) t3) (I t6 t7)) (J (I (I t8 (J t7 [[1]])) t5) (I t9 (J [[1]] [[1]])))) t10) (I (I (I (I t11 t7) (J [[1]] [[1]])) t3) t5))) (V (I (I (J (I (I t1 t13) t3) (I t6 t14)) (J (I (I t8 (J t14 [[1]])) t5) (I t9 t15))) t10) (I (I (I (I t11 t14) t15) t3) t5))) (V (I (I (J (I (I t1 t16) t3) (I t6 t17)) (J (I (I t8 (J t17 [[1]])) t5) (I t9 t18))) t10) (I (I (I (I t11 t17) t18) t3) t5)))
lemma Vy (a u:ℤ)(b:0<=a)(c:0<=u):0<=4*((((4*a+u+4)+1)*((4*a+u+4)+2)*1*(4*(5*a+u+5)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(2*(5*a+u+5)-(a+1))*((4*a+u+4)+2*1))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*1)+1)*(2*(5*a+u+5)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(4*(5*a+u+5)-(a+1))*(1+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*1)*(1+1)*(4*(5*a+u+5)-(a+1))*(2*(5*a+u+5)-(a+1)))+((((4*a+u+4)+1)*((4*a+u+4)+2)*((4*a+u+4)+2*(a+1))*(4*(5*a+u+5)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(2*(5*a+u+5)-(a+1))*((4*a+u+4)+2*((4*a+u+4)+2*(a+1))))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*((4*a+u+4)+2*(a+1)))+1)*(2*(5*a+u+5)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(4*(5*a+u+5)-(a+1))*(((4*a+u+4)+2*(a+1))+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*((4*a+u+4)+2*(a+1)))*(((4*a+u+4)+2*(a+1))+1)*(4*(5*a+u+5)-(a+1))*(2*(5*a+u+5)-(a+1)))-((((4*a+u+4)+1)*((4*a+u+4)+2)*(2-(4*a+u+4)-2*(a+1))*(4*(5*a+u+5)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*(2*(5*a+u+5)-(a+1))*((4*a+u+4)+2*(2-(4*a+u+4)-2*(a+1))))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*(2-(4*a+u+4)-2*(a+1)))+1)*(2*(5*a+u+5)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(4*(5*a+u+5)-(a+1))*((2-(4*a+u+4)-2*(a+1))+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*(2-(4*a+u+4)-2*(a+1)))*((2-(4*a+u+4)-2*(a+1))+1)*(4*(5*a+u+5)-(a+1))*(2*(5*a+u+5)-(a+1))):=by
 have h:=Io b c (p:=J3) (by decide);dsimp only[J3]at h;simp only[Gj,Gq,Gk,Gr,Ga,Gw,Gx]at h;exact h
def Jq:P3:=
 let t0:=(G3 (G3 (G2 [[[4]]] [[[0,1]]]) [[[],[1]]]) [[[4]]])
 let t1:=(G3 (G3 t0 (G2 [[[2]]] (G3 [[[0,1]]] [[[1]]]))) [[],[[1]]])
 let t2:=(G2 [[[2]]] t1)
 let t3:=(G5 (G3 (G2 [[[2]]] t0) t2) (G3 [[[0,1]]] [[[1]]]))
 let t4:=(G3 (G3 (G2 [[[5]]] [[[0,1]]]) [[[],[1]]]) [[[5]]])
 let t5:=(G3 t4 t0)
 let t6:=(G5 (G3 t0 t1) (G3 [[[0,1]]] [[[1]]]))
 let t7:=(G3 t0 t2)
 let t8:=(G3 t1 [[[1]]])
 let t9:=(J2 (G3 t4 [[[2]]]) 2)
 (G5 (G5 (G2 (G2 (G3 (G2 (G2 (G2 (G3 t0 [[[1]]]) (G3 t0 [[[2]]])) t1) t3) (G2 (G2 (G2 (G3 t5 [[[1]]]) (G3 (G3 [[[0,1]]] [[[1]]]) [[[2]]])) t6) t7)) (G3 (G2 (G2 (G2 t0 (G5 t0 [[[1]]])) (G3 t7 [[[1]]])) t6) (G2 (G2 (G2 (G3 [[[0,1]]] [[[1]]]) (G3 t5 [[[3]]])) t3) t8))) t9) (G2 (G2 (G2 (G2 (G2 (G2 (J2 (G3 t4 [[[1]]]) 3) (G3 t4 [[[3]]])) (G5 t9 [[[15]]])) t7) t8) t3) t6)) (G2 (G2 (G2 [[[1600]]] (J2 (G5 (G2 [[[1]]] [[],[[1]]]) (G2 [[[1]]] (J2 [[[0,1]]] 2))) 2)) (J2 [[[0,1]]] 4)) (J2 [[],[[1]]] 2)))
lemma Se (a u t:ℤ)(b:0<=a)(c:0<=u)(d:0<=t):0<=(((4*a+u+4)+1)*((4*a+u+4)+2)*((4*a+u+4)+2*(a+1)+t)*(2*(4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t)-(a+1))+((5*a+u+5)+(4*a+u+4)+1)*((a+1)+2)*((4*a+u+4)+((4*a+u+4)+2*(a+1)+t)-(a+1))*((4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t)))*((4*a+u+4)*((4*a+u+4)-1)*(((4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t))+1)*((4*a+u+4)+((4*a+u+4)+2*(a+1)+t)-(a+1))+(a+1)*((5*a+u+5)+(4*a+u+4)+3)*(2*(4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t)-(a+1))*(((4*a+u+4)+2*(a+1)+t)+1))*((5*a+u+5)+2)^2-((5*a+u+5)+1)^3*((5*a+u+5)+3)*(((5*a+u+5)+2)^2-15)*((4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t))*(((4*a+u+4)+2*(a+1)+t)+1)*(2*(4*a+u+4)+2*((4*a+u+4)+2*(a+1)+t)-(a+1))*((4*a+u+4)+((4*a+u+4)+2*(a+1)+t)-(a+1)):=by
 have h:=Vr b c d (p:=Jq) (by decide);dsimp only[Jq]at h;simp only[J4,Ow,O7,R3,It,Rz,Va,Kb]at h;have e:0<=1600*(1*t-1*a^2)^2*a^4*t^2:=by positivity
 linarith
def Vz:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[41]])
 let t1:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let t2:=(J (I [[2]] [[0,1]]) [[80]])
 let t3:=(V (I [[4]] t1) t2)
 let t4:=(J t1 t0)
 let t5:=(V (I [[2]] t1) t2)
 let t6:=(G6 (J t1 [[4]]) 2)
 (V (I (I (J (I (I (J t0 [[2]]) (J t0 [[4]])) t3) (I (I (I [[2]] (J t4 [[2]])) (J t2 [[4]])) t5)) (J (I (I (I [[2]] t0) (V t0 [[2]])) t5) (I (I t2 (J t4 [[6]])) t3))) t6) (I (I (I (I (I [[2]] t3) t5) (G6 (J t1 [[2]]) 3)) (J t1 [[6]])) (V t6 [[60]])))
lemma X8 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):0<=(7*a+277)^6*(((((a+u+41)+2)*((a+u+41)+4)*(4*(3*a+u+121)-(2*a+80))+2*((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(2*(3*a+u+121)-(2*a+80)))*(2*(a+u+41)*((a+u+41)-2)*(2*(3*a+u+121)-(2*a+80))+(2*a+80)*((3*a+u+121)+(a+u+41)+6)*(4*(3*a+u+121)-(2*a+80)))*((3*a+u+121)+4)^2-2*(4*(3*a+u+121)-(2*a+80))*(2*(3*a+u+121)-(2*a+80))*((3*a+u+121)+2)^3*((3*a+u+121)+6)*(((3*a+u+121)+4)^2-60))):=by
 refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=Vz) (d:=6) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Vz];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def Jr:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[41]])
 let t1:=(J t0 [[2]])
 let t2:=(J t0 [[4]])
 let t3:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let t4:=(J (I [[2]] [[0,1]]) [[80]])
 let t5:=(V (I [[4]] t3) t4)
 let t6:=(J t3 t0)
 let t7:=(J t6 [[2]])
 let t8:=(J t4 [[4]])
 let t9:=(V (I [[2]] t3) t4)
 let t10:=(J (I (I t1 t2) t5) (I (I (I [[2]] t7) t8) t9))
 let t11:=(I [[2]] t0)
 let t12:=(V t0 [[2]])
 let t13:=(J t6 [[6]])
 let t14:=(J (I (I t11 t12) t9) (I (I t4 t13) t5))
 let t15:=(G6 (J t3 [[4]]) 2)
 let t16:=(G6 (J t3 [[2]]) 3)
 let t17:=(J t3 [[6]])
 let t18:=(V t15 [[60]])
 (Af (J (I (I [[4]] (V (I (I t10 t14) t15) (I (I (I (I (I [[2]] t5) t9) t16) t17) t18))) (I t0 (J t11 t4))) (I (V (I (J (I t10 (J (I (I (I t0 t12) t1) t9) (I (I (I [[2]] t4) t13) t5))) (I (I (I (I t7 t8) t9) t0) t14)) t15) (I (I (I (I (I t2 t5) t9) t16) t17) t18)) (I [[4]] t4))))
lemma Sf (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):0<=(7*a+277)^8*(-(4*((((a+u+41)+2)*((a+u+41)+4)*(4*(3*a+u+121)-(2*a+80))+2*((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(2*(3*a+u+121)-(2*a+80)))*(2*(a+u+41)*((a+u+41)-2)*(2*(3*a+u+121)-(2*a+80))+(2*a+80)*((3*a+u+121)+(a+u+41)+6)*(4*(3*a+u+121)-(2*a+80)))*((3*a+u+121)+4)^2-2*(4*(3*a+u+121)-(2*a+80))*(2*(3*a+u+121)-(2*a+80))*((3*a+u+121)+2)^3*((3*a+u+121)+6)*(((3*a+u+121)+4)^2-60))*((a+u+41)*(2*(a+u+41)+(2*a+80)))+(((((a+u+41)+2)*((a+u+41)+4)*(4*(3*a+u+121)-(2*a+80))+2*((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(2*(3*a+u+121)-(2*a+80)))*((a+u+41)*((a+u+41)-2)*((a+u+41)+2)*(2*(3*a+u+121)-(2*a+80))+2*(2*a+80)*((3*a+u+121)+(a+u+41)+6)*(4*(3*a+u+121)-(2*a+80)))+(((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(2*(3*a+u+121)-(2*a+80))*(a+u+41))*(2*(a+u+41)*((a+u+41)-2)*(2*(3*a+u+121)-(2*a+80))+(2*a+80)*((3*a+u+121)+(a+u+41)+6)*(4*(3*a+u+121)-(2*a+80))))*((3*a+u+121)+4)^2-((a+u+41)+4)*(4*(3*a+u+121)-(2*a+80))*(2*(3*a+u+121)-(2*a+80))*((3*a+u+121)+2)^3*((3*a+u+121)+6)*(((3*a+u+121)+4)^2-60))*(4*(2*a+80)))):=by
 refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=Jr) (d:=8) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Jr];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Au,Gr,Ga,Gw,Gx]
def R0:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[41]])
 let t1:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let t2:=(J t1 t0)
 let t3:=(J (I [[2]] [[0,1]]) [[80]])
 let t4:=(G6 (J t1 [[4]]) 2)
 (V (I (I (J (I (J t0 [[2]]) (J t0 [[4]])) (I (J t2 [[2]]) (J t3 [[4]]))) (J (I t0 (V t0 [[2]])) (I t3 (J t2 [[6]])))) t4) (I (I (G6 (J t1 [[2]]) 3) (J t1 [[6]])) (V t4 [[60]])))
lemma Bn (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):0<=(7*a+277)^3*(((((a+u+41)+2)*((a+u+41)+4)+((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4))*((a+u+41)*((a+u+41)-2)+(2*a+80)*((3*a+u+121)+(a+u+41)+6))*((3*a+u+121)+4)^2-((3*a+u+121)+2)^3*((3*a+u+121)+6)*(((3*a+u+121)+4)^2-60))):=by
 refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=R0) (d:=3) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[R0];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def R1:P2:=
 let q2_:=(J (I [[2]] [[0,1]]) [[80]])
 let p2_:=(J (J [[0,1]] [[],[1]]) [[41]])
 let D2_:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let A4_:=(I (J p2_ [[2]]) (J p2_ [[4]]))
 let B4_:=(I (J (J D2_ p2_) [[2]]) (J q2_ [[4]]))
 let E4_:=(I p2_ (V p2_ [[2]]))
 let F4_:=(I q2_ (J (J D2_ p2_) [[6]]))
 let D2sq4_:=(G6 (J D2_ [[4]]) 2)
 let Tn64_:=(I (I (G6 (J D2_ [[2]]) 3) (J D2_ [[6]])) (V D2sq4_ [[60]]))
 let a1_:=(J A4_ B4_)
 let a0_:=(I (J A4_ (I [[2]] B4_)) p2_)
 let b2p_:=(J E4_ F4_)
 let b1p_:=(J (I (I [[2]] E4_) (J p2_ [[2]])) (I F4_ (J p2_ [[8]])))
 let b0p_:=(I F4_ p2_)
 let c3_:=(V (I (I a1_ b2p_) D2sq4_) Tn64_)
 let c2_:=(V (I (J (I a1_ b1p_) (I a0_ b2p_)) D2sq4_) (I (J (I [[3]] p2_) [[8]]) Tn64_))
 let c1_:=(V (I (J (I (I [[8]] a1_) b0p_) (I a0_ b1p_)) D2sq4_) (I (I [[2]] (J (G6 p2_ 2) (I [[12]] p2_))) Tn64_))
 let c0_:=(V (I (I a0_ b0p_) D2sq4_) (I (I [[2]] (G6 p2_ 2)) Tn64_))
 let s0n_:=(I p2_ (J (I [[2]] p2_) q2_))
 let s0d_:=(I [[4]] q2_)
 (J (J (J (I (I [[64]] c3_) (G6 s0n_ 3)) (I (I (I [[8]] c2_) (G6 s0n_ 2)) s0d_)) (I (I c1_ s0n_) (G6 s0d_ 2))) (I c0_ (G6 s0d_ 3)))
lemma X9 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):
 let q2:ℤ:=2*a+80
 let p2:ℤ:=a+u+41
 let D2:ℤ:=3*a+u+121
 let A4:ℤ:=(p2+2)*(p2+4)
 let B4:ℤ:=(D2+p2+2)*(q2+4)
 let E4:ℤ:=p2*(p2-2)
 let F4:ℤ:=q2*(D2+p2+6)
 let D2sq4:ℤ:=(D2+4)^2
 let Tn64:ℤ:=(D2+2)^3*(D2+6)*(D2sq4-60)
 let a1:ℤ:=A4+B4
 let a0:ℤ:=(A4+2*B4)*p2
 let b2p:ℤ:=E4+F4
 let b1p:ℤ:=2*E4*(p2+2)+F4*(p2+8)
 let b0p:ℤ:=F4*p2
 let c3:ℤ:=a1*b2p*D2sq4-Tn64
 let c2:ℤ:=(a1*b1p+a0*b2p)*D2sq4-(3*p2+8)*Tn64
 let c1:ℤ:=(8*a1*b0p+a0*b1p)*D2sq4-2*(p2^2+12*p2)*Tn64
 let c0:ℤ:=a0*b0p*D2sq4-2*p2^2*Tn64
 let s0n:ℤ:=p2*(2*p2+q2)
 let s0d:ℤ:=4*q2
 0<=(7*a+277)^10*(64*c3*s0n^3+8*c2*s0n^2*s0d+c1*s0n*s0d^2+c0*s0d^3):=by
 intro q2 p2 D2 A4 B4 E4 F4 D2sq4 Tn64 a1 a0 b2p b1p b0p c3 c2 c1 c0 s0n s0d;refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=R1) (d:=10) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[R1];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx];rfl
def V1:P2:=
 let q2_:=(J (I [[2]] [[0,1]]) [[80]])
 let p2_:=(J (J [[0,1]] [[],[1]]) [[41]])
 let D2_:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let A4_:=(I (J p2_ [[2]]) (J p2_ [[4]]))
 let B4_:=(I (J (J D2_ p2_) [[2]]) (J q2_ [[4]]))
 let E4_:=(I p2_ (V p2_ [[2]]))
 let F4_:=(I q2_ (J (J D2_ p2_) [[6]]))
 let D2sq4_:=(G6 (J D2_ [[4]]) 2)
 let Tn64_:=(I (I (G6 (J D2_ [[2]]) 3) (J D2_ [[6]])) (V D2sq4_ [[60]]))
 let a1_:=(J A4_ B4_)
 let a0_:=(I (J A4_ (I [[2]] B4_)) p2_)
 let b2p_:=(J E4_ F4_)
 let b1p_:=(J (I (I [[2]] E4_) (J p2_ [[2]])) (I F4_ (J p2_ [[8]])))
 let b0p_:=(I F4_ p2_)
 let c3_:=(V (I (I a1_ b2p_) D2sq4_) Tn64_)
 let c2_:=(V (I (J (I a1_ b1p_) (I a0_ b2p_)) D2sq4_) (I (J (I [[3]] p2_) [[8]]) Tn64_))
 let c1_:=(V (I (J (I (I [[8]] a1_) b0p_) (I a0_ b1p_)) D2sq4_) (I (I [[2]] (J (G6 p2_ 2) (I [[12]] p2_))) Tn64_))
 let s0n_:=(I p2_ (J (I [[2]] p2_) q2_))
 let s0d_:=(I [[4]] q2_)
 let b2_:=(J (I (I [[24]] c3_) s0n_) (I c2_ s0d_))
 let b1_:=(J (J (I (I [[192]] c3_) (G6 s0n_ 2)) (I (I (I [[16]] c2_) s0n_) s0d_)) (I c1_ (G6 s0d_ 2)))
 (V (I (I [[4]] c3_) b1_) (G6 b2_ 2))
lemma K1 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):
 let q2:ℤ:=2*a+80
 let p2:ℤ:=a+u+41
 let D2:ℤ:=3*a+u+121
 let A4:ℤ:=(p2+2)*(p2+4)
 let B4:ℤ:=(D2+p2+2)*(q2+4)
 let E4:ℤ:=p2*(p2-2)
 let F4:ℤ:=q2*(D2+p2+6)
 let D2sq4:ℤ:=(D2+4)^2
 let Tn64:ℤ:=(D2+2)^3*(D2+6)*(D2sq4-60)
 let a1:ℤ:=A4+B4
 let a0:ℤ:=(A4+2*B4)*p2
 let b2p:ℤ:=E4+F4
 let b1p:ℤ:=2*E4*(p2+2)+F4*(p2+8)
 let b0p:ℤ:=F4*p2
 let c3:ℤ:=a1*b2p*D2sq4-Tn64
 let c2:ℤ:=(a1*b1p+a0*b2p)*D2sq4-(3*p2+8)*Tn64
 let c1:ℤ:=(8*a1*b0p+a0*b1p)*D2sq4-2*(p2^2+12*p2)*Tn64
 let s0n:ℤ:=p2*(2*p2+q2)
 let s0d:ℤ:=4*q2
 let b2:ℤ:=24*c3*s0n+c2*s0d
 let b1:ℤ:=192*c3*s0n^2+16*c2*s0n*s0d+c1*s0d^2
 0<=(7*a+277)^12*(4*c3*b1-b2^2):=by
 intro q2 p2 D2 A4 B4 E4 F4 D2sq4 Tn64 a1 a0 b2p b1p b0p c3 c2 c1 s0n s0d b2 b1;refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=V1) (d:=12) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[V1];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx];rfl
def Og:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[41]])
 let t1:=(J (J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]]) t0)
 let t2:=(J (I [[2]] [[0,1]]) [[80]])
 let t3:=(I t0 (J (I [[2]] t0) t2))
 let t4:=(I [[4]] t2)
 let t5:=(I t0 t4)
 let t6:=(J t5 (I [[4]] t3))
 (V (I (I (I (I [[8]] (I (I (I (J t1 [[2]]) (J t2 [[4]])) t0) (V t0 [[2]]))) t3) t6) (J t6 (I [[2]] t4))) (I (I (I [[2]] (I (I (I (J t0 [[2]]) (J t0 [[4]])) t2) (J t1 [[6]]))) (J t3 t4)) (G6 (J (I [[8]] t3) t5) 2)))
lemma Uz (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):0<=(7*a+277)^9*(8*(((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(a+u+41)*((a+u+41)-2))*((a+u+41)*(2*(a+u+41)+(2*a+80)))*((a+u+41)*(4*(2*a+80))+4*((a+u+41)*(2*(a+u+41)+(2*a+80))))*((a+u+41)*(4*(2*a+80))+4*((a+u+41)*(2*(a+u+41)+(2*a+80)))+2*(4*(2*a+80)))-2*(((a+u+41)+2)*((a+u+41)+4)*(2*a+80)*((3*a+u+121)+(a+u+41)+6))*(((a+u+41)*(2*(a+u+41)+(2*a+80)))+(4*(2*a+80)))*(8*((a+u+41)*(2*(a+u+41)+(2*a+80)))+(a+u+41)*(4*(2*a+80)))^2):=by
 refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=Og) (d:=9) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Og];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def O0:P2:=
 let t0:=(J (J [[0,1]] [[],[1]]) [[41]])
 let t1:=(J (J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]]) t0)
 let t2:=(J (I [[2]] [[0,1]]) [[80]])
 let t3:=(I t0 (J (I [[2]] t0) t2))
 let t4:=(I [[4]] t2)
 let t5:=(J t0 [[2]])
 let t6:=(J (I [[8]] t3) (I t0 t4))
 (V (I (I [[4]] (I (I (I (J t1 [[2]]) (J t2 [[4]])) t0) (V t0 [[2]]))) (J (J (I [[48]] (G6 t3 2)) (I (I (J (I [[16]] t0) [[16]]) t3) t4)) (I (I t0 t5) (G6 t4 2)))) (I (I (I (I t5 (J t0 [[4]])) t2) (J t1 [[6]])) (J (G6 t6 2) (I (I [[16]] (J t3 t4)) t6))))
lemma U5 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):0<=(7*a+277)^7*(4*(((3*a+u+121)+(a+u+41)+2)*((2*a+80)+4)*(a+u+41)*((a+u+41)-2))*(48*((a+u+41)*(2*(a+u+41)+(2*a+80)))^2+(16*(a+u+41)+16)*((a+u+41)*(2*(a+u+41)+(2*a+80)))*(4*(2*a+80))+(a+u+41)*((a+u+41)+2)*(4*(2*a+80))^2)-(((a+u+41)+2)*((a+u+41)+4)*(2*a+80)*((3*a+u+121)+(a+u+41)+6))*((8*((a+u+41)*(2*(a+u+41)+(2*a+80)))+(a+u+41)*(4*(2*a+80)))^2+16*(((a+u+41)*(2*(a+u+41)+(2*a+80)))+(4*(2*a+80)))*(8*((a+u+41)*(2*(a+u+41)+(2*a+80)))+(a+u+41)*(4*(2*a+80))))):=by
 refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=O0) (d:=7) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[O0];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def Oh:P2:=
 let q2_:=(J (I [[2]] [[0,1]]) [[80]])
 let p2_:=(J (J [[0,1]] [[],[1]]) [[41]])
 let D2_:=(J (J (I [[3]] [[0,1]]) [[],[1]]) [[121]])
 let A4_:=(I (J p2_ [[2]]) (J p2_ [[4]]))
 let B4_:=(I (J (J D2_ p2_) [[2]]) (J q2_ [[4]]))
 let E4_:=(I p2_ (V p2_ [[2]]))
 let F4_:=(I q2_ (J (J D2_ p2_) [[6]]))
 let Y2_:=(J q2_ [[2]])
 let rn_:=(V (I [[58]] Y2_) (I [[11]] p2_))
 let rd_:=(I [[10]] Y2_)
 let P4_:=(V (J (G6 p2_ 2) (I [[2]] p2_)) [[4]])
 let smn_:=(J (I (I [[7]] P4_) rd_) (I (I [[25]] (V p2_ [[4]])) rn_))
 let smd_:=(I [[100]] rn_)
 (V (I (I (I (I [[8]] (I B4_ E4_)) smn_) (J (I p2_ smd_) (I [[4]] smn_))) (J (J (I p2_ smd_) (I [[4]] smn_)) (I [[2]] smd_))) (I (I (I [[2]] (I A4_ F4_)) (J smn_ smd_)) (G6 (J (I [[8]] smn_) (I p2_ smd_)) 2)))
lemma H0 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=7*a+277):
 let q2:ℤ:=2*a+80
 let p2:ℤ:=a+u+41
 let D2:ℤ:=3*a+u+121
 let A4:ℤ:=(p2+2)*(p2+4)
 let B4:ℤ:=(D2+p2+2)*(q2+4)
 let E4:ℤ:=p2*(p2-2)
 let F4:ℤ:=q2*(D2+p2+6)
 let Y2:ℤ:=q2+2
 let rn:ℤ:=58*Y2-11*p2
 let rd:ℤ:=10*Y2
 let P4:ℤ:=p2^2+2*p2-4
 let smn:ℤ:=7*P4*rd+25*(p2-4)*rn
 let smd:ℤ:=100*rn
 0<=(7*a+277)^9*(8*(B4*E4)*smn*(p2*smd+4*smn)*(p2*smd+4*smn+2*smd)-2*(A4*F4)*(smn+smd)*(8*smn+p2*smd)^2):=by
 intro q2 p2 D2 A4 B4 E4 F4 Y2 rn rd P4 smn smd;refine Gl (Gg (L:=(G0 (W [7] [0,1]) [277])) (p:=Oh) (d:=9) b c e (f.trans (by simp only[G7,Gb,G8,Gc])) (by decide) (by decide)) ?_;dsimp only[Oh];simp only[G7,Gb,G8,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx];rfl
def Vk:P2:=
 let t0:=(I [[500]] (J [[0,1]] [[21]]))
 let t1:=(J (I [[1000]] (J [[0,1]] [[21]])) [[],[1]])
 let t2:=(J (J t0 t1) t0)
 let t3:=(J (V (I [[2]] t1) t0) [[500]])
 let t4:=(I [[1500]] (J [[0,1]] [[21]]))
 let t5:=(J t4 (I [[2]] t3))
 (V (I (I (I (I [[4]] (I (I (I (J t2 [[500]]) (J t1 [[1000]])) (J [[0,1]] [[21]])) (V (J [[0,1]] [[21]]) [[1]]))) t3) t5) (J t5 [[1500]])) (I (I (I (I (I (J (J [[0,1]] [[21]]) [[1]]) (J (J [[0,1]] [[21]]) [[2]])) t1) (J t2 [[1500]])) (J t3 [[1500]])) (G6 (J (I [[4]] t3) t4) 2)))
lemma Kp (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=42*(a+21)^2-333*(a+21)-1042):0<=(42*(a+21)^2-333*(a+21)-1042)^5*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(2*(1000*(a+21)+u)-(500*(a+21))+500)*((1500*(a+21))+2*(2*(1000*(a+21)+u)-(500*(a+21))+500))*(((1500*(a+21))+2*(2*(1000*(a+21)+u)-(500*(a+21))+500))+1500)-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((2*(1000*(a+21)+u)-(500*(a+21))+500)+1500)*(4*(2*(1000*(a+21)+u)-(500*(a+21))+500)+(1500*(a+21)))^2):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=Vk) (d:=5) b c e (f.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[Vk];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def V2:P2:=
 let t0:=(I [[500]] (J [[0,1]] [[21]]))
 let t1:=(J (I [[1000]] (J [[0,1]] [[21]])) [[],[1]])
 let t2:=(J (J t0 t1) t0)
 let t3:=(I [[4]] (I (I (I (J t2 [[500]]) (J t1 [[1000]])) (J [[0,1]] [[21]])) (V (J [[0,1]] [[21]]) [[1]])))
 let t4:=(J (V (I [[2]] t1) t0) [[500]])
 let t5:=(I [[1500]] (J [[0,1]] [[21]]))
 let t6:=(J t5 (I [[2]] t4))
 let t7:=(J (J [[0,1]] [[21]]) [[1]])
 let t8:=(I (I (I t7 (J (J [[0,1]] [[21]]) [[2]])) t1) (J t2 [[1500]]))
 let t9:=(J t4 [[1500]])
 let t10:=(J (I [[4]] t4) t5)
 let t11:=(G6 t10 2)
 (J (I [[3]] (V (I (I (I t3 t4) t6) (J t6 [[1500]])) (I (I t8 t9) t11))) (I (V (V (J (I [[84]] (G6 (J [[0,1]] [[21]]) 2)) (I [[834]] (J [[0,1]] [[21]]))) [[1584]]) t4) (V (I t3 (J (J (I [[12]] (G6 t4 2)) (I (J (I [[12000]] (J [[0,1]] [[21]])) [[6000]]) t4)) (I (I [[2250000]] (J [[0,1]] [[21]])) t7))) (I t8 (J t11 (I (I [[8]] t9) t10))))))
lemma K2 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=42*(a+21)^2-333*(a+21)-1042):0<=(42*(a+21)^2-333*(a+21)-1042)^4*(3*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(2*(1000*(a+21)+u)-(500*(a+21))+500)*((1500*(a+21))+2*(2*(1000*(a+21)+u)-(500*(a+21))+500))*(((1500*(a+21))+2*(2*(1000*(a+21)+u)-(500*(a+21))+500))+1500)-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((2*(1000*(a+21)+u)-(500*(a+21))+500)+1500)*(4*(2*(1000*(a+21)+u)-(500*(a+21))+500)+(1500*(a+21)))^2)+((84*(a+21)^2+834*(a+21)-1584)-(2*(1000*(a+21)+u)-(500*(a+21))+500))*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(12*(2*(1000*(a+21)+u)-(500*(a+21))+500)^2+(12000*(a+21)+6000)*(2*(1000*(a+21)+u)-(500*(a+21))+500)+2250000*(a+21)*((a+21)+1))-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((4*(2*(1000*(a+21)+u)-(500*(a+21))+500)+(1500*(a+21)))^2+8*((2*(1000*(a+21)+u)-(500*(a+21))+500)+1500)*(4*(2*(1000*(a+21)+u)-(500*(a+21))+500)+(1500*(a+21)))))):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=V2) (d:=4) b c e (f.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[V2];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def V3:P2:=
 let t0:=(I [[500]] (J [[0,1]] [[21]]))
 let t1:=(J (I [[1000]] (J [[0,1]] [[21]])) [[],[1]])
 let t2:=(J (J t0 t1) t0)
 let t3:=(I [[4]] (I (I (I (J t2 [[500]]) (J t1 [[1000]])) (J [[0,1]] [[21]])) (V (J [[0,1]] [[21]]) [[1]])))
 let t4:=(V (J (I [[84]] (G6 (J [[0,1]] [[21]]) 2)) (I [[834]] (J [[0,1]] [[21]]))) [[1584]])
 let t5:=(I [[1500]] (J [[0,1]] [[21]]))
 let t6:=(J t5 (I [[2]] t4))
 let t7:=(J (J [[0,1]] [[21]]) [[1]])
 let t8:=(I (I (I t7 (J (J [[0,1]] [[21]]) [[2]])) t1) (J t2 [[1500]]))
 let t9:=(J t4 [[1500]])
 let t10:=(J (I [[4]] t4) t5)
 let t11:=(G6 t10 2)
 (V (I [[3]] (V (I (I (I t3 t4) t6) (J t6 [[1500]])) (I (I t8 t9) t11))) (I (V t4 (J (V (I [[2]] t1) t0) [[500]])) (V (I t3 (J (J (I [[12]] (G6 t4 2)) (I (J (I [[12000]] (J [[0,1]] [[21]])) [[6000]]) t4)) (I (I [[2250000]] (J [[0,1]] [[21]])) t7))) (I t8 (J t11 (I (I [[8]] t9) t10))))))
lemma K3 (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=42*(a+21)^2-333*(a+21)-1042):0<=(42*(a+21)^2-333*(a+21)-1042)^3*(3*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(84*(a+21)^2+834*(a+21)-1584)*((1500*(a+21))+2*(84*(a+21)^2+834*(a+21)-1584))*(((1500*(a+21))+2*(84*(a+21)^2+834*(a+21)-1584))+1500)-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((84*(a+21)^2+834*(a+21)-1584)+1500)*(4*(84*(a+21)^2+834*(a+21)-1584)+(1500*(a+21)))^2)-((84*(a+21)^2+834*(a+21)-1584)-(2*(1000*(a+21)+u)-(500*(a+21))+500))*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(12*(84*(a+21)^2+834*(a+21)-1584)^2+(12000*(a+21)+6000)*(84*(a+21)^2+834*(a+21)-1584)+2250000*(a+21)*((a+21)+1))-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((4*(84*(a+21)^2+834*(a+21)-1584)+(1500*(a+21)))^2+8*((84*(a+21)^2+834*(a+21)-1584)+1500)*(4*(84*(a+21)^2+834*(a+21)-1584)+(1500*(a+21)))))):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=V3) (d:=3) b c e (f.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[V3];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def Vl:P2:=
 let t0:=(I [[500]] (J [[0,1]] [[21]]))
 let t1:=(J (I [[1000]] (J [[0,1]] [[21]])) [[],[1]])
 let t2:=(J (J t0 t1) t0)
 let t3:=(V (J (I [[84]] (G6 (J [[0,1]] [[21]]) 2)) (I [[834]] (J [[0,1]] [[21]]))) [[1584]])
 let t4:=(I [[1500]] (J [[0,1]] [[21]]))
 let t5:=(J t4 (I [[2]] t3))
 (V (I (I (I (I [[4]] (I (I (I (J t2 [[500]]) (J t1 [[1000]])) (J [[0,1]] [[21]])) (V (J [[0,1]] [[21]]) [[1]]))) t3) t5) (J t5 [[1500]])) (I (I (I (I (I (J (J [[0,1]] [[21]]) [[1]]) (J (J [[0,1]] [[21]]) [[2]])) t1) (J t2 [[1500]])) (J t3 [[1500]])) (G6 (J (I [[4]] t3) t4) 2)))
lemma Kq (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=42*(a+21)^2-333*(a+21)-1042):0<=(42*(a+21)^2-333*(a+21)-1042)^2*(4*((((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)*(a+21)*((a+21)-1))*(84*(a+21)^2+834*(a+21)-1584)*((1500*(a+21))+2*(84*(a+21)^2+834*(a+21)-1584))*(((1500*(a+21))+2*(84*(a+21)^2+834*(a+21)-1584))+1500)-(((a+21)+1)*((a+21)+2)*(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500))*((84*(a+21)^2+834*(a+21)-1584)+1500)*(4*(84*(a+21)^2+834*(a+21)-1584)+(1500*(a+21)))^2):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=Vl) (d:=2) b c e (f.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[Vl];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def Vm:P2:=
 let t0:=(I [[500]] (J [[0,1]] [[21]]))
 let t1:=(J (I [[1000]] (J [[0,1]] [[21]])) [[],[1]])
 let t2:=(J t0 t1)
 let t3:=(J t2 t0)
 let t4:=(G6 (J t2 [[1000]]) 2)
 (V (I (I (I [[4]] (J (I (I [[250000]] (J (J [[0,1]] [[21]]) [[1]])) (J (J [[0,1]] [[21]]) [[2]])) (I (J t3 [[500]]) (J t1 [[1000]])))) (I [[4]] (J (I (I [[250000]] (J [[0,1]] [[21]])) (V (J [[0,1]] [[21]]) [[1]])) (I t1 (J t3 [[1500]]))))) t4) (I (I (I [[16]] (G6 (J t2 [[500]]) 3)) (J t2 [[1500]])) (V t4 [[3750000]])))
lemma Bb (a u v:ℤ)(b:0<=a)(c:0<=u)(e:0<=v)(f:u+v=42*(a+21)^2-333*(a+21)-1042):0<=(42*(a+21)^2-333*(a+21)-1042)^4*((4*((250000*((a+21)+1)*((a+21)+2))+(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+500)*((1000*(a+21)+u)+1000)))*(4*((250000*(a+21)*((a+21)-1))+(1000*(a+21)+u)*(((500*(a+21))+(1000*(a+21)+u))+(500*(a+21))+1500)))*(((500*(a+21))+(1000*(a+21)+u))+1000)^2-16*(((500*(a+21))+(1000*(a+21)+u))+500)^3*(((500*(a+21))+(1000*(a+21)+u))+1500)*((((500*(a+21))+(1000*(a+21)+u))+1000)^2-3750000)):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=Vm) (d:=4) b c e (f.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[Vm];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx]
def Vn:P2:=
 let p_:=(J [[0,1]] [[21]])
 let q5_:=(J (I [[1000]] p_) [[],[1]])
 let p5_:=(I [[500]] p_)
 let D5_:=(J p5_ q5_)
 let As_:=(I [[250000]] (I (J p_ [[1]]) (J p_ [[2]])))
 let Bs_:=(I (J (J D5_ p5_) [[500]]) (J q5_ [[1000]]))
 let Es_:=(I [[250000]] (I p_ (V p_ [[1]])))
 let Fs_:=(I q5_ (J (J D5_ p5_) [[1500]]))
 let D2sq_:=(G6 (J D5_ [[1000]]) 2)
 let Tn_:=(I (I (G6 (J D5_ [[500]]) 3) (J D5_ [[1500]])) (V D2sq_ [[3750000]]))
 let a1_:=(I [[4]] (J As_ Bs_))
 let a0_:=(I (J As_ (I [[2]] Bs_)) p_)
 let b2p_:=(I [[4]] (J Es_ Fs_))
 let b1p_:=(J (I (I [[2]] Es_) (J p_ [[1]])) (I Fs_ (J p_ [[4]])))
 let b0p_:=(I Fs_ p_)
 let c3_:=(V (I (I a1_ b2p_) D2sq_) (I [[16]] Tn_))
 let c2_:=(V (I (J (I a1_ b1p_) (I a0_ b2p_)) D2sq_) (I (J (I [[12]] p_) [[16]]) Tn_))
 let c1_:=(V (I (J (I a1_ b0p_) (I a0_ b1p_)) D2sq_) (I (J (I [[2]] (G6 p_ 2)) (I [[12]] p_)) Tn_))
 let c0_:=(V (I (I a0_ b0p_) D2sq_) (I (I [[2]] (G6 p_ 2)) Tn_))
 let sminn_:=(J (V (I [[2]] q5_) p5_) [[500]])
 (J (J (J (I c3_ (G6 sminn_ 3)) (I (I c2_ (G6 sminn_ 2)) [[1500]])) (I (I c1_ sminn_) [[2250000]])) (I c0_ [[3375000000]]))
lemma Kr (p0 u v:ℤ)(h4:0<=p0)(hu:0<=u)(hv:0<=v)(hL:u+v=42*(p0+21)^2-333*(p0+21)-1042)(p q5 p5 D5 As Bs Es Fs a Tn a1 a0 i j k c3 c2 c1 c0 b:ℤ)(h3:p=p0+21)(l:q5=1000*p+u)(m:p5=500*p)(n:D5=p5+q5)(q:As=250000*((p+1)*(p+2)))(r:Bs=(D5+p5+500)*(q5+1000))(s:Es=250000*(p*(p-1)))(t:Fs=q5*(D5+p5+1500))(e:a=(D5+1000)^2)(w:Tn=(D5+500)^3*(D5+1500)*(a-3750000))(x:a1=4*(As+Bs))(y:a0=(As+2*Bs)*p)(f:i=4*(Es+Fs))(g:j=2*Es*(p+1)+Fs*(p+4))(h:k=Fs*p)(z:c3=a1*i*a-16*Tn)(h0:c2=(a1*j+a0*i)*a-(12*p+16)*Tn)(h1:c1=(a1*k+a0*j)*a-(2*p^2+12*p)*Tn)(h2:c0=a0*k*a-2*p^2*Tn)(c:b=2*q5-p5+500):0<=(42*(p0+21)^2-333*(p0+21)-1042)^7*(c3*b^3+c2*b^2*1500+c1*b*2250000+c0*3375000000):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=Vn) (d:=7) h4 hu hv (hL.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[Vn];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx];rw[<- h3,<- l,<- m,<- n,<- q,<- r,<- s,<- t,<- e,<- w,<- x,<- y,<- f,<- g,<- h,<- z,<- h0,<- h1,<- h2,<- c]
def Op:P2:=
 let p_:=(J [[0,1]] [[21]])
 let q5_:=(J (I [[1000]] p_) [[],[1]])
 let p5_:=(I [[500]] p_)
 let D5_:=(J p5_ q5_)
 let As_:=(I [[250000]] (I (J p_ [[1]]) (J p_ [[2]])))
 let Bs_:=(I (J (J D5_ p5_) [[500]]) (J q5_ [[1000]]))
 let Es_:=(I [[250000]] (I p_ (V p_ [[1]])))
 let Fs_:=(I q5_ (J (J D5_ p5_) [[1500]]))
 let D2sq_:=(G6 (J D5_ [[1000]]) 2)
 let Tn_:=(I (I (G6 (J D5_ [[500]]) 3) (J D5_ [[1500]])) (V D2sq_ [[3750000]]))
 let a1_:=(I [[4]] (J As_ Bs_))
 let a0_:=(I (J As_ (I [[2]] Bs_)) p_)
 let b2p_:=(I [[4]] (J Es_ Fs_))
 let b1p_:=(J (I (I [[2]] Es_) (J p_ [[1]])) (I Fs_ (J p_ [[4]])))
 let b0p_:=(I Fs_ p_)
 let c3_:=(V (I (I a1_ b2p_) D2sq_) (I [[16]] Tn_))
 let c2_:=(V (I (J (I a1_ b1p_) (I a0_ b2p_)) D2sq_) (I (J (I [[12]] p_) [[16]]) Tn_))
 let c1_:=(V (I (J (I a1_ b0p_) (I a0_ b1p_)) D2sq_) (I (J (I [[2]] (G6 p_ 2)) (I [[12]] p_)) Tn_))
 let sminn_:=(J (V (I [[2]] q5_) p5_) [[500]])
 let b2_:=(J (I (I [[3]] c3_) sminn_) (I c2_ [[1500]]))
 let b1_:=(J (J (I (I [[3]] c3_) (G6 sminn_ 2)) (I (I (I [[2]] c2_) sminn_) [[1500]])) (I c1_ [[2250000]]))
 (V (I (I [[4]] c3_) b1_) (G6 b2_ 2))
lemma Hf (p0 u v:ℤ)(h5:0<=p0)(hu:0<=u)(hv:0<=v)(hL:u+v=42*(p0+21)^2-333*(p0+21)-1042)(p q5 p5 D5 As Bs Es Fs b Tn a1 a0 i j h3 c3 c2 c1 a b2 b1:ℤ)(h4:p=p0+21)(k:q5=1000*p+u)(l:p5=500*p)(m:D5=p5+q5)(n:As=250000*((p+1)*(p+2)))(q:Bs=(D5+p5+500)*(q5+1000))(r:Es=250000*(p*(p-1)))(s:Fs=q5*(D5+p5+1500))(e:b=(D5+1000)^2)(t:Tn=(D5+500)^3*(D5+1500)*(b-3750000))(w:a1=4*(As+Bs))(x:a0=(As+2*Bs)*p)(f:i=4*(Es+Fs))(g:j=2*Es*(p+1)+Fs*(p+4))(h:h3=Fs*p)(y:c3=a1*i*b-16*Tn)(z:c2=(a1*j+a0*i)*b-(12*p+16)*Tn)(h0:c1=(a1*h3+a0*j)*b-(2*p^2+12*p)*Tn)(c:a=2*q5-p5+500)(h1:b2=3*c3*a+c2*1500)(h2:b1=3*c3*a^2+2*c2*a*1500+c1*2250000):0<=(42*(p0+21)^2-333*(p0+21)-1042)^10*(4*c3*b1-b2^2):=by
 refine Gl (Gg (L:=(Z (Z (W [42] (Gp (G0 [0,1] [21]) 2)) (W [333] (G0 [0,1] [21]))) [1042])) (p:=Op) (d:=10) h5 hu hv (hL.trans (by simp only[G7,Gb,G8,Gh,G9,Gc])) (by decide) (by decide)) ?_;dsimp only[Op];simp only[G7,Gb,G8,Gh,G9,Gc,Gj,Gq,Gk,Gr,Ga,Gw,Gx];rw[<- h4,<- k,<- l,<- m,<- n,<- q,<- r,<- s,<- e,<- t,<- w,<- x,<- f,<- g,<- h,<- y,<- z,<- h0,<- c,<- h1,<- h2]
def I7 (p q:ℕ):Bool:=
 let D:ℤ:=p+q
 let P:ℤ:=p*p+p-1
 let X:ℤ:=D+2+p
 let Y:ℤ:=q+1
 let A:ℤ:=(p+1)*(p+2)
 let B:ℤ:=(D+1+p)*(q+2)
 let E:ℤ:=p*(p-1)
 let F:ℤ:=q*(D+3+p)
 let D2sq:ℤ:=(D+2)*(D+2)
 let Tn:ℤ:=(D+1)*(D+1)*(D+1)*(D+3)*(D2sq-15)
 let r8_n:ℤ:=(700*D+600)*P*X*Y-56*(D+2)*X*Y-55*(D+2)*P*(X*X+Y*Y)
 let r8_d:ℤ:=100*(D+2)*P*X*Y
 let sm_n:ℤ:=14*P*r8_d+25*((p:ℤ)-2)*r8_n
 let sm_d:ℤ:=50*r8_n
 let s0_n:ℤ:=(p:ℤ)*(2*p+q)
 let s0_d:ℤ:=2*q
 let smin_i:ℤ:=max 1 ((2*(q:ℤ)-p+3)/3)
 if r8_n<=0 then false else
 let st_n:ℤ:=if smin_i*s0_d<=s0_n then s0_n else smin_i
 let st_d:ℤ:=if smin_i*s0_d<=s0_n then s0_d else 1
 let a1:ℤ:=4*(A+B)
 let a0:ℤ:=(A+2*B)*p
 let b2p:ℤ:=4*(E+F)
 let b1p:ℤ:=2*E*(p+1)+F*(p+4)
 let b0p:ℤ:=F*p
 let c3:ℤ:=a1*b2p*D2sq-16*Tn
 let c2:ℤ:=(a1*b1p+a0*b2p)*D2sq-2*(6*p+8)*Tn
 let c1:ℤ:=(a1*b0p+a0*b1p)*D2sq-2*(p*p+6*p)*Tn
 let c0:ℤ:=a0*b0p*D2sq-2*p*p*Tn
 let b2:ℤ:=3*c3*st_n+c2*st_d
 let b1:ℤ:=3*c3*st_n*st_n+2*c2*st_n*st_d+c1*st_d*st_d
 let b0:ℤ:=c3*st_n*st_n*st_n+c2*st_n*st_n*st_d+c1*st_n*st_d*st_d+c0*st_d*st_d*st_d
 let pm_ok:Bool:=(0< c3) && (0<=b0) && (b2*b2<=4*c3*b1)
 let xdn:ℤ:=4*D-q
 let xdd:ℤ:=2*D-q
 let nd_ok:Bool:=if smin_i*s0_d<=s0_n then
  let u1:ℤ:=A*xdn+2*B*xdd
  let u0:ℤ:=B*xdd*p
  let v1:ℤ:=2*E*xdd+F*xdn
  let v0:ℤ:=E*(p+1)*xdd+F*xdn
  let d2:ℤ:=u1*v1*D2sq-2*xdn*xdd*Tn
  let d1:ℤ:=(u1*v0+u0*v1)*D2sq-(p+2)*xdn*xdd*Tn
  let d0:ℤ:=u0*v0*D2sq-p*xdn*xdd*Tn
  (0< d2) &&
  (0<=d2*smin_i*smin_i+d1*smin_i+d0) &&
  (0<=d2*s0_n*s0_n+d1*s0_n*s0_d+d0*s0_d*s0_d) &&
  ((0<=2*d2*smin_i+d1) || (2*d2*s0_n+d1*s0_d<=0) || (d1*d1<=4*d2*d0))
  else true
 let s1_ok:Bool:=if smin_i==1 then
  (A*F*xdn*xdn*2<=B*E*xdd*xdd*(p+2)*(p+3)) ||
  (2*(p+2)*Tn<=(A*E*(p+3)+2*(p+2)*B*F)*D2sq)
  else true
 let smin2:ℤ:=max 2 smin_i
 let sm_i:ℤ:=sm_n/sm_d
 let s0_i:ℤ:=s0_n/s0_d
 let c4_ok:Bool:=if smin2<=sm_i then
  let hi_i:ℤ:=min sm_i s0_i
  let h1_ok:Bool:=if smin2<=hi_i then
   (A*F*xdn*xdn*hi_i*(hi_i+1)<=B*E*xdd*xdd*(p+2*hi_i)*(p+2*hi_i+1))
   else true
  let a_i:ℤ:=max smin2 (s0_i+1)
  let h2_ok:Bool:=if a_i<=sm_i then
   let H2 (sv:ℤ):ℤ:=A*F*(sv+1)*(4*sv+p)*(4*sv+p)-4*B*E*sv*(p+2*sv)*(p+2*sv+1)
   let H2p (sv:ℤ):ℤ:=A*F*((4*sv+p)*(4*sv+p)+8*(sv+1)*(4*sv+p)) -
    4*B*E*(12*sv*sv+(8*p+4)*sv+p*(p+1))
   if A*F<=B*E then (H2 a_i<=0) && (H2p a_i<=0)
   else
    let L_i:ℤ:=sm_i-a_i
    (H2 a_i<=0) && (H2 sm_i<=0) &&
     ((H2p a_i<=0) || ((0<=3*(-H2 a_i)-L_i*H2p a_i) && (0<=3*(-H2 sm_i)+L_i*H2p sm_i)))
   else true
  h1_ok && h2_ok
  else true
 pm_ok && nd_ok && s1_ok && c4_ok
def St (q:ℕ):ℕ->Bool
 | 0=> true
 | k+1=>(if 2<=k/\4<=k+q then I7 k q else true) && St q k
def Ic (lo:ℕ):ℕ->Bool
 | 0=> true
 | n+1=> St (lo+n) (4*(lo+n)) && Ic lo n
def O4 (q:ℕ):ℕ->Bool
 | 0=> true
 | p+1=> (if 16<=p/\2*p<=q/\500*q<42*p*p+667*p-1042 then I7 p q else true) &&
  O4 q p
def Rd:ℕ->Bool
 | 0=> true
 | q+1=>(if 40<=q then O4 q 21 else true) && Rd q
lemma Ks:Rd 59=true:=by decide
lemma Xa:Ic 1 12=true:=by decide
lemma Xb:Ic 13 6=true:=by decide
lemma Xc:Ic 19 5=true:=by decide
lemma Xd:Ic 24 4=true:=by decide
lemma Xe:Ic 28 3=true:=by decide
lemma Xf:Ic 31 3=true:=by decide
lemma Xg:Ic 34 3=true:=by decide
lemma Xh:Ic 37 3=true:=by decide
lemma R {z:ℤ}(h:0<=z):(0:Q)<=(z:Q):=by exact_mod_cast h
lemma O {a b:Q}(h:0<=a)(heq:a=b):0<=b:=heq ▸ h
lemma Gm {ι:Type*}(s:Finset ι)(t α β:ι->Q)(T:Q) (c:0<=T) (b:∀ i∈s,0<=t i) (hα:∀ i∈s,0<=α i) (hβ:∀ i∈s,0<=β i) (a:∀ i∈s,0< t i->T<=α i*β i) : T*(∑ i∈s,t i)^2<=(∑ i∈s,α i*t i)*(∑ i∈s,β i*t i):=by
 have p:2*((∑ i∈s,α i*t i)*(∑ i∈s,β i*t i)-T*(∑ i∈s,t i)^2)=∑ i∈s,∑ j∈s,(α i*β j+α j*β i-2*T)*(t i*t j):=by
  have k:(∑ i∈s,α i*t i)*(∑ j∈s,β j*t j)=∑ i∈s,∑ j∈s,(α i*β j)*(t i*t j):=by
   rw[sum_mul_sum];refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> by ring
  have h1':(∑ i∈s,α i*t i)*(∑ j∈s,β j*t j)=∑ i∈s,∑ j∈s,(α j*β i)*(t i*t j):=by
   rw[k,sum_comm];refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> by ring
  have m:(∑ i∈s,t i)^2=∑ i∈s,∑ j∈s,(t i*t j):=by
   rw[sq,sum_mul_sum]
  calc 2*((∑ i∈s,α i*t i)*(∑ i∈s,β i*t i)-T*(∑ i∈s,t i)^2)
        =(∑ i∈s,∑ j∈s,(α i*β j)*(t i*t j))+(∑ i∈s,∑ j∈s,(α j*β i)*(t i*t j)) -
         2*T*(∑ i∈s,∑ j∈s,(t i*t j)):=by rw[<- k,<- h1',<- m];ring
   _=∑ i∈s,∑ j∈s,(α i*β j+α j*β i-2*T)*(t i*t j):=by
    rw[mul_sum];simp_rw [mul_sum,<- sum_add_distrib,<- sum_sub_distrib];refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> by ring
 suffices hnn:0<=∑ i∈s,∑ j∈s,(α i*β j+α j*β i-2*T)*(t i*t j) by linarith
 refine sum_nonneg fun i hi=> sum_nonneg fun j hj=> ?_;have e:=b i hi;have f:=b j hj
 rcases e.eq_or_lt with hti0 | htip
 . rw[<- hti0];ring_nf;exact le_rfl
 . rcases f.eq_or_lt with htj0 | htjp
   . rw[<- htj0];ring_nf;exact le_rfl
   . have g:=a i hi htip;have h:=a j hj htjp;have hαi:=hα i hi;have hαj:=hα j hj;have hβi:=hβ i hi;have hβj:=hβ j hj;have n:(2*T)^2<=(α i*β j+α j*β i)^2:=by
      have l:T*T<=(α i*β i)*(α j*β j):=mul_le_mul g h c (mul_nonneg hαi hβi);nlinarith [sq_nonneg (α i*β j - α j*β i)]
     have d:2*T<=α i*β j+α j*β i:=by
      nlinarith [mul_nonneg hαi hβj,mul_nonneg hαj hβi]
     exact mul_nonneg (sub_nonneg.mpr d) (mul_nonneg htip.le htjp.le)
lemma Js (f c g i e j d b a:ℤ) (l:0<=f) (v:0<=c) (m:0<=g) (p:0<=i) (u:0<=e) (q:0<=j) (n:e<=d) (w:0<=c^2-f*g) (k:0< a) (r:b*e^2<=a*(i*j)) (s:c^2*a<=4*f*g*b) (t:64*f*g*d*(a-b)<= (c^2-f*g)*(36*c-64*d)*a) : 8*c*e<=3*(c^2-f*g)+4*(f*j+g*i):=by
 set x:=c^2-f*g
 by_cases htriv:8*c*e<=3*x
 . nlinarith [mul_nonneg l q,mul_nonneg m p]
 . push Not at htriv;have h5:0< e:=by
    by_contra h;push Not at h;have h0:e=0:=le_antisymm h u;rw[h0,mul_zero]at htriv;linarith
   have y:0< d:=lt_of_lt_of_le h5 n;have h9:64*f*g*(i*j)<=(4*(f*j+g*i))^2:=by
    nlinarith [sq_nonneg (f*j-g*i)]
   suffices hsq:(8*c*e-3*x)^2<=64*f*g*(i*j) by
    have h1:(8*c*e-3*x)^2<=(4*(f*j+g*i))^2:=le_trans hsq h9;have h2:0<=4*(f*j+g*i):=(by nlinarith [mul_nonneg l q,mul_nonneg m p]);nlinarith
   by_cases hsub:4*c*e<=3*x
   . have hf:8*c*e-3*x<=4*c*e:=(by linarith);have hc:(8*c*e-3*x)^2<=(4*c*e)^2:=(by nlinarith);have h3:(8*c*e-3*x)^2*a<=64*f*g*(i*j)*a:=by
      calc (8*c*e-3*x)^2*a
            <=(4*c*e)^2*a:=mul_le_mul_of_nonneg_right hc k.le
       _=16*(c^2*a)*e^2:=by ring
       _<=16*(4*f*g*b)*e^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by norm_num)) (sq_nonneg _)
       _=64*f*g*(b*e^2):=by ring
       _<=64*f*g*(a*(i*j)):=mul_le_mul_of_nonneg_left r (mul_nonneg (mul_nonneg (by norm_num) l) m)
       _=64*f*g*(i*j)*a:=by ring
     exact le_of_mul_le_mul_right h3 k
   . push Not at hsub;have z:d*(8*c*e-3*x)<=e*(8*c*d-3*x):=by
      have ha:e*(8*c*d-3*x)-d*(8*c*e-3*x)=3*x*(d-e):=(by ring);have hg:0<=3*x*(d-e):=mul_nonneg (by linarith) (sub_nonneg.mpr n);linarith
     have h8:d^2*(8*c*e-3*x)^2<=e^2*(8*c*d-3*x)^2:=by
      have h6:0<=d*(8*c*e-3*x):=mul_nonneg y.le (by linarith);have hb:0<=e*(8*c*d-3*x):=le_trans h6 z;have h3:=mul_le_mul z z h6 hb;linarith [show (d*(8*c*e-3*x))*(d*(8*c*e-3*x))=d^2*(8*c*e-3*x)^2 by ring,show (e*(8*c*d-3*x))*(e*(8*c*d-3*x))=e^2*(8*c*d-3*x)^2 by ring]
     have h7:3*x<=4*c*d:=by
      have:4*c*e<=4*c*d:=mul_le_mul_of_nonneg_left n (by linarith)
      linarith
     have he:9*x^2*a<=12*c*d*x*a:=by
      have h1:9*x^2<=12*c*d*x:=by
       have:=mul_le_mul_of_nonneg_left h7 (show 0<=3*x by linarith)
       linarith
      exact mul_le_mul_of_nonneg_right h1 k.le
     have h4:(8*c*d-3*x)^2*a<=64*f*g*b*d^2:=by
      have hh:64*f*g*b*d^2-(8*c*d-3*x)^2*a=d*(x*(48*c-64*d)*a-64*f*g*d*(a-b)) -
       9*x^2*a:=by dsimp only[x];ring
      have hd:0<=d*(x*(36*c-64*d)*a-64*f*g*d*(a-b)):=mul_nonneg y.le (sub_nonneg.mpr t);have ha:d*(x*(48*c-64*d)*a-64*f*g*d*(a-b)) -
       d*(x*(36*c-64*d)*a-64*f*g*d*(a-b))=
       12*c*d*x*a:=by ring
      linarith
     have h3:(d^2*a)*(8*c*e-3*x)^2<=(d^2*a)*(64*f*g*(i*j)):=by
      calc (d^2*a)*(8*c*e-3*x)^2
            =a*(d^2*(8*c*e-3*x)^2):=by ring
       _<=a*(e^2*(8*c*d-3*x)^2):=mul_le_mul_of_nonneg_left h8 k.le
       _=e^2*((8*c*d-3*x)^2*a):=by ring
       _<=e^2*(64*f*g*b*d^2):=mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
       _=64*f*g*d^2*(b*e^2):=by ring
       _<=64*f*g*d^2*(a*(i*j)):=mul_le_mul_of_nonneg_left r (by positivity)
       _=(d^2*a)*(64*f*g*(i*j)):=by ring
     exact le_of_mul_le_mul_left h3 (mul_pos (sq_pos_of_pos y) k)
lemma Xi (b a c e d f k:ℤ) (g:0<=b) (n:0<=a) (h:0<=c) (i:0<=e) (j:0<=f) (l:d<=k) (q:5*a*k<=3*(a^2-b*c)) (p:9*a^2<=16*b*c) (m:d^2<=4*(e*f)) : 8*a*d<=3*(a^2-b*c)+4*(b*f+c*e):=by
 set r:=a^2-b*c
 by_cases htriv:8*a*d<=3*r
 . nlinarith [mul_nonneg g j,mul_nonneg h i]
 . push Not at htriv;have u:8*a*d-3*r<=3*a*d:=by
    have:5*a*d<=5*a*k:=mul_le_mul_of_nonneg_left l (by linarith)
    linarith
   have s:(8*a*d-3*r)^2<=(4*(b*f+c*e))^2:=by
    calc (8*a*d-3*r)^2
          <=(3*a*d)^2:=by nlinarith
     _=(9*a^2)*d^2:=by ring
     _<=(16*b*c)*d^2:=mul_le_mul_of_nonneg_right p (sq_nonneg _)
     _<=(16*b*c)*(4*(e*f)):=mul_le_mul_of_nonneg_left m (by positivity)
     _=64*b*c*(e*f):=by ring
     _<=(4*(b*f+c*e))^2:=by nlinarith [sq_nonneg (b*f-c*e)]
   have t:0<=4*(b*f+c*e):=(by nlinarith [mul_nonneg g j,mul_nonneg h i]);nlinarith
lemma Xj (d c e f a g b:ℤ) (i:0<=d) (j:0<=e) (k:0<=f) (n:0<=a) (l:0<=g) (m:a<=b) (q:0<=c^2-d*e) (r:(8*c*b-3*(c^2-d*e))^2<=32*d*e*b^2) (p:a^2<=2*(f*g)) : 8*c*a<=3*(c^2-d*e)+4*(d*g+e*f):=by
 set t:=c^2-d*e
 by_cases htriv:8*c*a<=3*t
 . nlinarith [mul_nonneg i l,mul_nonneg j k]
 . push Not at htriv;have v:0< a:=by
    by_contra h;push Not at h;have h0:a=0:=le_antisymm h n;rw[h0,mul_zero]at htriv;linarith
   have u:0< b:=lt_of_lt_of_le v m;have s:b*(8*c*a-3*t)<=a*(8*c*b-3*t):=by
    have h1:a*(8*c*b-3*t)-b*(8*c*a-3*t)=3*t*(b-a):=(by ring);have h2:0<=3*t*(b-a):=mul_nonneg (by linarith) (sub_nonneg.mpr m);linarith
   have x:b^2*(8*c*a-3*t)^2<=a^2*(8*c*b-3*t)^2:=by
    have w:0<=b*(8*c*a-3*t):=mul_nonneg u.le (by linarith);have z:0<=a*(8*c*b-3*t):=le_trans w s;have y:=mul_le_mul s s w z;linarith [show (b*(8*c*a-3*t))*(b*(8*c*a-3*t))=b^2*(8*c*a-3*t)^2 by ring,show (a*(8*c*b-3*t))*(a*(8*c*b-3*t))=a^2*(8*c*b-3*t)^2 by ring]
   have y:b^2*(8*c*a-3*t)^2<=b^2*(4*(d*g+e*f))^2:=by
    calc b^2*(8*c*a-3*t)^2
          <=a^2*(8*c*b-3*t)^2:=x
     _<=a^2*(32*d*e*b^2):=mul_le_mul_of_nonneg_left r (sq_nonneg _)
     _=32*d*e*b^2*a^2:=by ring
     _<=32*d*e*b^2*(2*(f*g)):=mul_le_mul_of_nonneg_left p (by positivity)
     _=b^2*(64*d*e*(f*g)):=by ring
     _<=b^2*(4*(d*g+e*f))^2:=mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d*g-e*f)]) (sq_nonneg _)
   have h3:(8*c*a-3*t)^2<=(4*(d*g+e*f))^2:=le_of_mul_le_mul_left y (sq_pos_of_pos u);have h2:0<=4*(d*g+e*f):=(by nlinarith [mul_nonneg i l,mul_nonneg j k]);nlinarith
lemma O5 (f g:ℕ->ℤ)(r:ℕ) : G (r+1)*(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))= ∑ a∈range (r+1), (G (a+1)*(f (a+1):Q)*(g (r-a):Q)+ G (r+1-a)*(f a:Q)*(g (r+1-a):Q)):=by
 rw[sum_add_distrib];have c:∑ a∈range (r+1),G (a+1)*(f (a+1):Q)*(g (r-a):Q)=∑ a∈range (r+2),(a:Q)*(f a:Q)*(g (r+1-a):Q):=by
  symm;rw[sum_range_succ'];simp only[Nat.cast_zero,zero_mul,add_zero];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;rw[show r+1-(a+1)=r-a by omega]
 have d:∑ a∈range (r+1),G (r+1-a)*(f a:Q)*(g (r+1-a):Q)=∑ a∈range (r+2),G (r+1-a)*(f a:Q)*(g (r+1-a):Q):=by
  symm;rw[sum_range_succ];simp
 rw[c,d,<- sum_add_distrib,mul_sum];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;have b:G (r+1-a)+(a:Q)=G (r+1):=by
  (try dsimp[G]);exact_mod_cast (show r+1-a+a=r+1 by omega)
 linear_combination -((f a:Q)*(g (r+1-a):Q))*b
lemma Uk (f g:ℕ->ℤ)(r:ℕ) : G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))= ∑ a∈range (r+1), ((if 1<=a then (a:Q)*(f (a-1):Q)*(g (r-a):Q) else 0)+ (if a< r then (G (r-a))*(f a:Q)*(g (r-a - 1):Q) else 0)):=by
 rw[sum_add_distrib];have c:∑ a∈range (r+1),(if 1<=a then (a:Q)*(f (a-1):Q)*(g (r-a):Q) else 0)=∑ a∈range r,G (a+1)*(f a:Q)*(g (r-1 - a):Q):=by
  rw[sum_range_succ'];simp only[show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;rw[if_pos (by omega),Nat.add_sub_cancel,show r-(a+1)=r-1 - a by omega]
 have d:∑ a∈range (r+1),(if a< r then (G (r-a))*(f a:Q)*(g (r-a - 1):Q) else 0)=∑ a∈range r,G (r-a)*(f a:Q)*(g (r-1 - a):Q):=by
  rw[sum_range_succ];simp only[lt_self_iff_false,↓reduceIte,add_zero];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;rw[if_pos ha,show r-a - 1=r-1 - a by omega]
 rw[c,d,<- sum_add_distrib,mul_sum];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;have b:G (a+1)+G (r-a)=G (r+1):=by
  (try dsimp[G]);exact_mod_cast (show a+1+(r-a)=r+1 by omega)
 linear_combination -((f a:Q)*(g (r-1 - a):Q))*b
lemma Oq (f g:ℕ->ℤ)(m r:ℕ)(b:1<=m)(c:m<=r) : ∑ a∈range (r+1), (G (a+1)*(f (a+1):Q)*(g (r-a):Q)+ G (r+1-a)*(f a:Q)*(g (r+1-a):Q))= ∑ a∈range (r+1), (((if a=m-1 then (a:Q) else (G (a+1)))*(f (a+1):Q)*(g (r-a):Q))+ ((if a=m then (G (r+2-a)) else (G (r+1-a)))*(f a:Q)*(g (r+1-a):Q))):=by
 have h:∀ a∈range (r+1),(((if a=m-1 then (a:Q) else (G (a+1)))*(f (a+1):Q)*(g (r-a):Q))+((if a=m then (G (r+2-a)) else (G (r+1-a)))*(f a:Q)*(g (r+1-a):Q))) -
  (G (a+1)*(f (a+1):Q)*(g (r-a):Q)+G (r+1-a)*(f a:Q)*(g (r+1-a):Q))=
  (if a=m then (f m:Q)*(g (r+1-m):Q) else 0) -
  (if a=m-1 then (f m:Q)*(g (r+1-m):Q) else 0):=by
  intro a ha;rw[mem_range]at ha
  by_cases h1:a=m-1
  . have e:a ≠ m:=(by omega);rw[if_pos h1,if_neg e,if_neg e,if_pos h1,h1];rw[show m-1+1=m by omega,show r-(m-1)=r+1-m by omega];have d:G (m)=G (m-1)+1:=by (try dsimp[G]);exact_mod_cast (show m=m-1+1 by omega)
    rw[d];ring
  . by_cases e:a=m
    . rw[if_neg h1,if_pos e,if_pos e,if_neg h1,e];have d:G (r+2-m)=G (r+1-m)+1:=by
       (try dsimp[G]);exact_mod_cast (show r+2-m=r+1-m+1 by omega)
      rw[d];ring
    . rw[if_neg h1,if_neg e,if_neg e,if_neg h1];ring
 have j:∑ a∈range (r+1),((if a=m then (f m:Q)*(g (r+1-m):Q) else 0) -
  (if a=m-1 then (f m:Q)*(g (r+1-m):Q) else 0))=0:=by
  rw[sum_sub_distrib,sum_ite_eq',sum_ite_eq'];simp only[mem_range,show m< r+1 by omega,show m-1< r+1 by omega,↓reduceIte,sub_self]
 have i:=sum_congr rfl h;rw[sum_sub_distrib]at i;linarith
lemma Vo (u w:ℕ->ℤ)(D:ℕ) : G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))= ∑ p∈range (D+1), ((if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)+ (if p< D then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)):=by
 rw[sum_add_distrib];have b:∑ p∈range (D+1),(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)=∑ p∈range D,G (p+2)*(u p:Q)*(w (D-1 - p):Q):=by
  rw[sum_range_succ'];simp only[show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[if_pos (by omega),Nat.add_sub_cancel,show D-(p+1)=D-1 - p by omega]
 have c:∑ p∈range (D+1),(if p< D then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)=∑ p∈range D,G (D-p+1)*(u p:Q)*(w (D-1 - p):Q):=by
  rw[sum_range_succ];simp only[lt_self_iff_false,↓reduceIte,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[if_pos hp,show D-p - 1=D-1 - p by omega]
 rw[b,c,<- sum_add_distrib,mul_sum];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;have a:G (p+2)+G (D-p+1)=G (D+3):=by
  (try dsimp[G]);exact_mod_cast (show p+2+(D-p+1)=D+3 by omega)
 linear_combination -((u p:Q)*(w (D-1 - p):Q))*a
lemma H1 (u w:ℕ->ℤ)(D:ℕ) : (G (D+1)^2)*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))= ∑ p∈range (D+1), ((G (p+1)^2)*(u (p+1):Q)*(w (D-p):Q)+ G (D+1+p)*G (D-p+1)*(u p:Q)*(w (D+1-p):Q)):=by
 rw[sum_add_distrib];have b:∑ p∈range (D+1),(G (p+1)^2)*(u (p+1):Q)*(w (D-p):Q)=∑ p∈range (D+2),((p:Q)^2)*(u p:Q)*(w (D+1-p):Q):=by
  symm;rw[sum_range_succ'];simp only[Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[show D+1-(p+1)=D-p by omega]
 have c:∑ p∈range (D+1),G (D+1+p)*G (D-p+1)*(u p:Q)*(w (D+1-p):Q)=∑ p∈range (D+2),G (D+1+p)*G (D+1-p)*(u p:Q)*(w (D+1-p):Q):=by
  symm;rw[sum_range_succ];simp only[Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[show D-p+1=D+1-p by omega]
 rw[b,c,<- sum_add_distrib,mul_sum];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;have d:G (D+1-p)=G (D+1)-(p:Q):=by
  (try dsimp[G]);exact_mod_cast (show ((D+1-p:ℕ):ℤ)=((D+1:ℕ):ℤ)-(p:ℤ) by omega)
 have a:G (D+1+p)=G (D+1)+(p:Q):=by push_cast;ring
 rw[d,a];ring
lemma H4 (u w:ℕ->ℤ)(D:ℕ) : G (D+1)*G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))= ∑ p∈range (D+1), ((if 1<=p then (((p:Q)^2-1)*(u (p-1):Q)*(w (D-p):Q)) else 0)+ (if p< D then (G (D-p+1)*G (D+3+p)*(u p:Q)*(w (D-p - 1):Q)) else 0)):=by
 rw[sum_add_distrib];have a:∑ p∈range (D+1),(if 1<=p then ((p:Q)^2-1)*(u (p-1):Q)*(w (D-p):Q) else 0)=∑ p∈range D,(G (p+1)^2-1)*(u p:Q)*(w (D-1 - p):Q):=by
  rw[sum_range_succ'];simp only[show ¬ (1:ℕ)<=0 by omega,↓reduceIte,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[if_pos (by omega),Nat.add_sub_cancel,show D-(p+1)=D-1 - p by omega]
 have b:∑ p∈range (D+1),(if p< D then (G (D-p+1))*G (D+3+p)*(u p:Q)*(w (D-p - 1):Q) else 0)=∑ p∈range D,G (D-p+1)*G (D+3+p)*(u p:Q)*(w (D-1 - p):Q):=by
  rw[sum_range_succ];simp only[lt_self_iff_false,↓reduceIte,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;rw[if_pos hp,show D-p - 1=D-1 - p by omega]
 rw[a,b,<- sum_add_distrib,mul_sum];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;have c:G (D-p+1)=(D:Q)-(p:Q)+1:=by
  (try dsimp[G]);exact_mod_cast (show ((D-p+1:ℕ):ℤ)=(D:ℤ)-(p:ℤ)+1 by omega)
 rw[c];push_cast;ring
lemma Ia {f:ℕ->ℤ} {m a:ℕ} (b:∀ i< m,((m+1-i:ℕ):ℤ)*((i+1:ℕ):ℤ)*f (i+1)= ((m-i:ℕ):ℤ)*((m+i+1:ℕ):ℤ)*f i) (c:a< m) : (f (a+1):Q)= (G (m-a)*G (m+a+1)/(G (m+1-a)*G (a+1)))*(f a:Q):=by
 have e:(G (m+1-a)*G (a+1))*(f (a+1):Q)=(G (m-a)*G (m+a+1))*(f a:Q):=by
  (try dsimp[G]);exact_mod_cast b a c
 have d:(G (m+1-a)*G (a+1)) ≠ 0:=by
  (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:m+1-a ≠ 0) (by omega:a+1 ≠ 0)
 rw[div_mul_eq_mul_div,eq_div_iff d,mul_comm];exact e
lemma Is {f:ℕ->ℤ} {m a:ℕ} (b:∀ i< m,((m+1-i:ℕ):ℤ)*((i+1:ℕ):ℤ)*f (i+1)= ((m-i:ℕ):ℤ)*((m+i+1:ℕ):ℤ)*f i) (c:1<=a) (d:a<=m) : (f (a-1):Q)= ((a:Q)*G (m+2-a)/(G (m+1-a)*G (m+a)))*(f a:Q):=by
 have h:=b (a-1) (by omega);rw[show m+1-(a-1)=m+2-a by omega,show a-1+1=a by omega,show m-(a-1)=m+1-a by omega,show m+(a-1)+1=m+a by omega]at h;have g:(G (m+2-a)*(a:Q))*(f a:Q)=(G (m+1-a)*G (m+a))*(f (a-1):Q):=by
  (try dsimp[G]);exact_mod_cast h
 have e:(G (m+1-a)*G (m+a)) ≠ 0:=by
  (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:m+1-a ≠ 0) (by omega:m+a ≠ 0)
 rw[div_mul_eq_mul_div,eq_div_iff e];linarith
lemma Gt {u:ℕ->ℤ} {m p:ℕ} (a:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (hp:p< m) : (u (p+1):Q)= (G (p+2)*G (m-p)/(G (p+1)*G (2*m-p)))*(u p:Q):=by
 have c:(G (p+1)*G (2*m-p))*(u (p+1):Q)=(G (p+2)*G (m-p))*(u p:Q):=by
  (try dsimp[G]);exact_mod_cast a p hp
 have b:(G (p+1)*G (2*m-p)) ≠ 0:=by
  (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:p+1 ≠ 0) (by omega:2*m-p ≠ 0)
 rw[div_mul_eq_mul_div,eq_div_iff b,mul_comm];exact c
lemma Ib {u:ℕ->ℤ} {m p:ℕ} (a:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (b:1<=p) (c:p<=m) : (u (p-1):Q)= ((p:Q)*G (2*m+1-p)/(G (p+1)*G (m+1-p)))*(u p:Q):=by
 have h:=a (p-1) (by omega);rw[show p-1+1=p by omega,show 2*m-(p-1)=2*m+1-p by omega,show p-1+2=p+1 by omega,show m-(p-1)=m+1-p by omega]at h;have e:((p:Q)*G (2*m+1-p))*(u p:Q)=(G (p+1)*G (m+1-p))*(u (p-1):Q):=by
  (try dsimp[G]);exact_mod_cast h
 have d:(G (p+1)*G (m+1-p)) ≠ 0:=by
  (try dsimp[G]);exact_mod_cast Nat.mul_ne_zero (by omega:p+1 ≠ 0) (by omega:m+1-p ≠ 0)
 rw[div_mul_eq_mul_div,eq_div_iff d];linarith
lemma Y0 (f g:ℕ->ℤ)(m mp r:ℕ) (j:2<=r) (p:r<=3) (k:m<=mp) (l:11<=m+mp) (e:∀ a,0<=f a) (c:∀ a,m< a->f a=0) (i:∀ a< m,((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*f (a+1)= ((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*f a) (h:∀ b,0<=g b) (d:∀ b< mp,((mp+1-b:ℕ):ℤ)*((b+1:ℕ):ℤ)*g (b+1)= ((mp-b:ℕ):ℤ)*((mp+b+1:ℕ):ℤ)*g b) : (∑ a∈range (r+1),f a*g (r-a))^2<= 4*(∑ a∈range r,f a*g (r-1 - a))* (∑ a∈range (r+2),f a*g (r+1-a)):=by
 have g7:6<=mp:=by omega
 suffices hQ:((1:Q)/4)*(∑ a∈range (r+1),(f a:Q)*(g (r-a):Q))^2<=(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q)) by
  have hZ:((∑ a∈range (r+1),f a*g (r-a):ℤ):Q)^2<=4*((∑ a∈range r,f a*g (r-1 - a):ℤ):Q)*((∑ a∈range (r+2),f a*g (r+1-a):ℤ):Q):=by
   push_cast;linarith
  exact_mod_cast hZ
 by_cases hmr:m< r
 . let t:ℕ->Q:=fun a=>(f a:Q)*(g (r-a):Q);let α:ℕ->Q:=fun a=> if a<=m then (G (mp-(r-a))*G (mp+(r-a)+1)) /
    (G (mp+1-(r-a))*G (r-a+1)) else 0
   let β:ℕ->Q:=fun a=> if a<=m then (G (r-a)*G (mp+2-(r-a))) /
    (G (mp+1-(r-a))*G (mp+(r-a))) else 0
   have hf:=Gm (range (r+1)) t α β (1/4) (by norm_num)
    (fun a _=> mul_nonneg (by exact_mod_cast e a) (by exact_mod_cast h _))
    (fun a _=> by dsimp only[α];split_ifs<;> positivity)
    (fun a _=> by dsimp only[β];split_ifs<;> positivity)
    (fun a ha hpos=> by
     rw[mem_range]at ha;have x:a<=m:=by
      by_contra hc;push Not at hc
      have:t a=0:=by simp[t,c a hc]
      linarith
     dsimp only[α,β];rw[if_pos x,if_pos x];set b:=r-a;have gc:1<=b:=(by omega);have gd:b<=3:=(by omega);have h1:(1:Q)/2<=(b:Q)/G (b+1):=by
      rw[div_le_div_iff₀ (by norm_num) (by positivity)];exact_mod_cast (show 1*(b+1)<=b*2 by omega)
     have h2:(3:Q)/4<=G (mp-b)/G (mp+1-b):=by
      rw[div_le_div_iff₀ (by norm_num) (by (try dsimp[G]);exact_mod_cast (show 0< mp+1-b by omega))];exact_mod_cast (show 3*(mp+1-b)<=(mp-b)*4 by omega)
     have h3:(1:Q)<=G (mp+2-b)/G (mp+1-b):=by
      rw[one_le_div (by (try dsimp[G]);exact_mod_cast (show 0< mp+1-b by omega))];exact_mod_cast (show mp+1-b<=mp+2-b by omega)
     have h4:(1:Q)<=G (mp+b+1)/G (mp+b):=by
      rw[one_le_div (by exact_mod_cast (show 0< mp+b by omega))];exact_mod_cast (show mp+b<=mp+b+1 by omega)
     have h6:(G (mp-b)*G (mp+b+1))/(G (mp+1-b)*G (b+1))*(((b:Q)*G (mp+2-b))/(G (mp+1-b)*G (mp+b)))=((b:Q)/G (b+1))*(G (mp-b)/G (mp+1-b))*(G (mp+2-b)/G (mp+1-b))*(G (mp+b+1)/G (mp+b)):=by
      ring
     rw[h6];have hs:(3:Q)/8<=((b:Q)/G (b+1))*(G (mp-b)/G (mp+1-b)):=by
      have:=mul_le_mul h1 h2 (by norm_num) (by positivity);linarith
     have ht:(1:Q)<=(G (mp+2-b)/G (mp+1-b))*(G (mp+b+1)/G (mp+b)):=by
      have:=mul_le_mul h3 h4 (by norm_num) (by positivity);linarith
     have:=mul_le_mul hs ht (by norm_num) (by positivity);linarith)
   have hu:∑ a∈range (r+1),α a*t a<=∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q):=by
    rw[sum_range_succ (n:=r+1)];have h7:0<=(f (r+1):Q)*(g (r+1-(r+1)):Q):=mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _)
    suffices h6:∑ a∈range (r+1),α a*t a=∑ a∈range (r+1),(f a:Q)*(g (r+1-a):Q) by linarith
    refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[α,t]
    by_cases x:a<=m
    . rw[if_pos x];have h5:=Ia d (a:=r-a) (by omega);rw[show r+1-a=r-a+1 by omega,h5];ring
    . rw[if_neg x,zero_mul,c a (by omega),Int.cast_zero,zero_mul]
   have hv:∑ a∈range (r+1),β a*t a=∑ a∈range r,(f a:Q)*(g (r-1 - a):Q):=by
    rw[sum_range_succ];have h7:β r*t r=0:=(by simp[β,show ¬ r<=m by omega]);rw[h7,add_zero];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[β,t]
    by_cases x:a<=m
    . rw[if_pos x];have h5:=Is d (a:=r-a) (by omega) (by omega);rw[show r-a - 1=r-1 - a by omega]at h5;rw[h5];ring
    . rw[if_neg x,zero_mul,c a (by omega),Int.cast_zero,zero_mul]
   have hd:0<=∑ a∈range r,(f a:Q)*(g (r-1 - a):Q):=sum_nonneg fun a _=> mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _)
   calc ((1:Q)/4)*(∑ a∈range (r+1),(f a:Q)*(g (r-a):Q))^2
         <=(∑ a∈range (r+1),α a*t a)*(∑ a∈range (r+1),β a*t a):=hf
    _<=(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q)):=by
     rw[hv];exact mul_le_mul_of_nonneg_right hu hd
 . push Not at hmr;let t:ℕ->Q:=fun a=>(f a:Q)*(g (r-a):Q);let s:ℕ->Q:=fun a=> if a< m then (G (m-a))*G (m+a+1)/G (m+1-a) else 0;let u:ℕ->Q:=fun a=> G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a));let q:ℕ->Q:=fun a=> if 1<=a then (a:Q)^2*G (m+2-a)/(G (m+1-a)*G (m+a)) else 0;let v:ℕ->Q:=fun a=> if a< r then (G (r-a))^2*G (mp+2-(r-a)) /
    (G (mp+1-(r-a))*G (mp+(r-a))) else 0
   have h8:G (r+1)*(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))=∑ a∈range (r+1),(s a+u a)*t a:=by
    rw[O5];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[s,u,t];have hg:=Ia d (a:=r-a) (by omega);rw[show r-a+1=r+1-a by omega]at hg;have hw:G (r+1-a)=G (r-a+1):=by
     (try dsimp[G]);exact_mod_cast (show r+1-a=r-a+1 by omega)
    have w:G (r+1-a)*(f a:Q)*(g (r+1-a):Q)=(G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a)))*((f a:Q)*(g (r-a):Q)):=by rw[hg,hw];field_simp
    by_cases x:a< m
    . rw[if_pos x];have hz:=Ia i x;have y:G (a+1)*(f (a+1):Q)*(g (r-a):Q)=(G (m-a)*G (m+a+1)/G (m+1-a))*((f a:Q)*(g (r-a):Q)):=by rw[hz];field_simp
      rw[y,w];ring
    . rw[if_neg x,zero_add,c (a+1) (by omega),Int.cast_zero,mul_zero,zero_mul,zero_add,w]
   have h9:G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))=∑ a∈range (r+1),(q a+v a)*t a:=by
    rw[Uk];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[q,v,t]
    have y:(if 1<=a then (a:Q)*(f (a-1):Q)*(g (r-a):Q) else 0)=(if 1<=a then (a:Q)^2*G (m+2-a) /
     (G (m+1-a)*G (m+a)) else 0)*((f a:Q)*(g (r-a):Q)):=by
     split_ifs with z
     . rw[Is i z (by omega)];ring
     . ring
    have w:(if a< r then (G (r-a))*(f a:Q)*(g (r-a - 1):Q) else 0)=(if a< r then (G (r-a))^2*G (mp+2-(r-a)) /
     (G (mp+1-(r-a))*G (mp+(r-a))) else 0)*((f a:Q)*(g (r-a):Q)):=by
     split_ifs with har
     . rw[Is d (a:=r-a) (by omega) (by omega)];ring
     . ring
    rw[y,w];ring
   have hf:=Gm (range (r+1)) t (fun a=> s a+u a) (fun a=> q a+v a)
    (G (r+1)^2/4) (by positivity)
    (fun a _=> mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _))
    (fun a _=> by dsimp only[s,u];split_ifs<;> positivity)
    (fun a _=> by dsimp only[q,v];split_ifs<;> positivity)
    (fun a ha _=> by
     rw[mem_range]at ha;set b:=r-a;have g0:a+b=r:=(by omega);have hm:(3:Q)/4*G (mp+b)<=u a:=by
      dsimp only[u];rw[le_div_iff₀ (by exact_mod_cast (show 0< mp+1-b by omega))];have g1:(3:Q)*G (mp+1-b)<=4*G (mp-b):=by
       (try dsimp[G]);exact_mod_cast (show 3*(mp+1-b)<=4*(mp-b) by omega)
      have g2:G (mp+b)<=G (mp+b+1):=by
       exact_mod_cast (show mp+b<=mp+b+1 by omega)
      nlinarith [show (0:Q)<=G (mp+b) by positivity,show (0:Q)<=G (mp-b) by positivity]
     have hn:(b:Q)^2/G (mp+b)<=v a:=by
      dsimp only[v]
      by_cases har:a< r
      . rw[if_pos har];have h1:(1:Q)<=G (mp+2-b)/G (mp+1-b):=by
         rw[one_le_div (by (try dsimp[G]);exact_mod_cast (show 0< mp+1-b by omega))];exact_mod_cast (show mp+1-b<=mp+2-b by omega)
        have h6:(b:Q)^2*G (mp+2-b)/(G (mp+1-b)*G (mp+b))=((b:Q)^2/G (mp+b))*(G (mp+2-b)/G (mp+1-b)):=(by ring);rw[h6];nlinarith [show (0:Q)<=(b:Q)^2/G (mp+b) by positivity]
      . rw[if_neg har];have g3:b=0:=(by omega);rw[g3];simp
     have ho:(a:Q)^2/G (m+a)<=q a:=by
      dsimp only[q]
      by_cases z:1<=a
      . rw[if_pos z];have h1:(1:Q)<=G (m+2-a)/G (m+1-a):=by
         rw[one_le_div (by (try dsimp[G]);exact_mod_cast (show 0< m+1-a by omega))];exact_mod_cast (show m+1-a<=m+2-a by omega)
        have h6:(a:Q)^2*G (m+2-a)/(G (m+1-a)*G (m+a))=((a:Q)^2/G (m+a))*(G (m+2-a)/G (m+1-a)):=(by ring);rw[h6];nlinarith [show (0:Q)<=(a:Q)^2/G (m+a) by positivity]
      . rw[if_neg z];have g4:a=0:=(by omega);rw[g4];simp
     by_cases ham2:a+2<=m
     . have hp:(2:Q)/3*G (m+a)<=s a:=by
        dsimp only[s];rw[if_pos (by omega)];rw[le_div_iff₀ (by exact_mod_cast (show 0< m+1-a by omega))];have g1:(2:Q)*G (m+1-a)<=3*G (m-a):=by
         (try dsimp[G]);exact_mod_cast (show 2*(m+1-a)<=3*(m-a) by omega)
        have g2:G (m+a)<=G (m+a+1):=by
         exact_mod_cast (show m+a<=m+a+1 by omega)
        nlinarith [show (0:Q)<=G (m+a) by positivity,show (0:Q)<=G (m-a) by positivity]
       have hh:(2:Q)/3*G (mp+b)<=u a:=(by nlinarith [show (0:Q)<=G (mp+b) by positivity]);have hx:(0:Q)<G (m+a):=(by exact_mod_cast (show 0< m+a by omega));have hy:(0:Q)<G (mp+b):=(by exact_mod_cast (show 0< mp+b by omega));have hi:((a:Q)+(b:Q))^2<=(G (m+a)+G (mp+b))*((a:Q)^2/G (m+a)+(b:Q)^2/G (mp+b)):=by
        have h0:0<=((a:Q)*G (mp+b)-(b:Q)*G (m+a))^2 /
         (G (m+a)*G (mp+b)):=by positivity
        have ge:(G (m+a)+G (mp+b))*((a:Q)^2/G (m+a)+(b:Q)^2/G (mp+b)) -
         ((a:Q)+(b:Q))^2=
         ((a:Q)*G (mp+b)-(b:Q)*G (m+a))^2 /
         (G (m+a)*G (mp+b)):=by field_simp;ring
        linarith
       have g5:G (r+1)^2/4<=(2:Q)/3*(r:Q)^2:=by
        push_cast;have g8:(2:Q)<=(r:Q):=(by exact_mod_cast j);nlinarith
       have hj:(a:Q)+(b:Q)=(r:Q):=(by exact_mod_cast g0);rw[hj]at hi;have h1:(2:Q)/3*(G (m+a)+G (mp+b))<=s a+u a:=(by linarith);have h2:(a:Q)^2/G (m+a)+(b:Q)^2/G (mp+b)<=q a+v a:=(by linarith);have g6:=mul_le_mul h1 h2 (by positivity) (by dsimp only[s,u];split_ifs<;> positivity);linarith
     . have gf:m<=4:=(by omega);have g9:7<=mp:=(by omega);have z:1<=a:=(by omega);have ga:(21:Q)/4<=u a:=by
        have:(7:Q)<=G (mp+b):=by exact_mod_cast (show 7<=mp+b by omega)
        linarith
       have hq:0<=s a:=by dsimp only[s];split_ifs<;> positivity
       have hr:0<=v a:=by dsimp only[v];split_ifs<;> positivity
       have hk:(1:Q)/2<=q a:=by
        dsimp only[q];rw[if_pos z]
        rw[le_div_iff₀ (mul_pos (by exact_mod_cast (show 0< m+1-a by omega))
         (by exact_mod_cast (show 0< m+a by omega)))]
        have hb:(m+1-a)*(m+a)<=2*(a*a*(m+2-a)):=by
         have:(m=2/\a=1)\/(m=2/\a=2)\/(m=3/\a=2)\/(m=3/\a=3)\/(m=4/\a=3):=by omega
         rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;> norm_num
        have hQ':G ((m+1-a)*(m+a))<=G (2*(a*a*(m+2-a))):=by
         (try dsimp[G]);exact_mod_cast hb
        push_cast at hQ' ⊢;rw[sq];linarith
       by_cases hr2':r=2
       . rw[hr2'];norm_num;nlinarith
       . have hr3':r=3:=(by omega);have gb:(1:Q)<=q a:=by
          dsimp only[q];rw[if_pos z]
          rw[le_div_iff₀ (mul_pos (by exact_mod_cast (show 0< m+1-a by omega))
           (by exact_mod_cast (show 0< m+a by omega)))]
          have hb:(m+1-a)*(m+a)<=a*a*(m+2-a):=by
           have:(a=m/\m=3)\/(a=m-1/\m=3)\/(a=m-1/\m=4):=by omega
           rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;> norm_num
          have hQ':G ((m+1-a)*(m+a))<=G (a*a*(m+2-a)):=by
           (try dsimp[G]);exact_mod_cast hb
          push_cast at hQ' ⊢;rw[sq];linarith
         rw[hr3'];norm_num;nlinarith)
   rw[<- h8,<- h9]at hf;have he:(0:Q)<G (r+1)^2:=(by positivity);have hl:G (r+1)^2*(((1:Q)/4)*(∑ a∈range (r+1),t a)^2)<=G (r+1)^2*((∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))):=(by linarith);exact le_of_mul_le_mul_left hl he
lemma Y1 (m mp D p:ℕ) (a:2<=D) (c:D<=3) (f:D<=m) (d:m<=mp) (e:11<=m+mp) (b:p<=D) :
 let al_p:Q:=if p< m then
  (if m=D/\p=m-1 then (p:Q)/G (p+1)
   else (G (p+2))*G (m-p)/G (2*m-p)) else 0
 let al_q:Q:=(if m=D/\p=m then (G (D-p+2))^2/G (D-p+1)
  else (G (D-p+2)))*G (mp-(D-p))/G (2*mp-(D-p))
 let be_p:Q:=if 1<=p then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0
 let be_q:Q:=if p< D then (G (D-p))*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0
 G (D+1)*G (D+3)/2<=(al_p+al_q)*(be_p+be_q):=by
 intro al_p al_q be_p be_q;have he:6<=mp:=(by omega);have h6:0<=be_p:=by dsimp only[be_p];split_ifs<;> positivity
 have u:0<=be_q:=by dsimp only[be_q];split_ifs<;> positivity
 have h7:0<=al_p:=by dsimp only[al_p];split_ifs<;> positivity
 have h8:0<=al_q:=by dsimp only[al_q];split_ifs<;> positivity
 have k:2*G (D-p)<=be_q:=by
  dsimp only[be_q]
  by_cases hlt:p< D
  . rw[if_pos hlt,le_div_iff₀ (by exact_mod_cast (show 0< mp+1-(D-p) by omega))]
    have:2*(D-p)*(mp+1-(D-p))<=(D-p)*(2*mp+1-(D-p)):=by
     have:2*(mp+1-(D-p))<=2*mp+1-(D-p):=by omega
     nlinarith
    exact_mod_cast this
  . rw[if_neg hlt,show D-p=0 by omega];simp
 have h9:2*(p:Q)<=be_p:=by
  dsimp only[be_p]
  by_cases t:1<=p
  . rw[if_pos t,le_div_iff₀ (by exact_mod_cast (show 0< m+1-p by omega))]
    have:2*p*(m+1-p)<=p*(2*m+1-p):=by
     have:2*(m+1-p)<=2*m+1-p:=by omega
     nlinarith
    exact_mod_cast this
  . rw[if_neg t,show p=0 by omega];simp
 by_cases hpm:p=m
 . have y:m=D:=(by omega);have r:D-p=0:=(by omega);have z:al_q=2:=by
    dsimp only[al_q];rw[if_pos ⟨y,hpm⟩,r];simp only[zero_add,Nat.sub_zero];have v:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp
   have g:be_p=(D:Q)*G (D+1):=by
    dsimp only[be_p];rw[if_pos (by omega)];rw[show 2*m+1-p=D+1 by omega,show m+1-p=1 by omega,show p=D by omega];simp
   rw[z,g];have s:(2:Q)<=(D:Q):=(by exact_mod_cast a);have hb:2*((D:Q)*G (D+1))<=(al_p+2)*((D:Q)*G (D+1)+be_q):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity);push_cast at hb ⊢;nlinarith
 . by_cases hsteal:m=D/\p=m-1
   . have h0:D-p=1:=(by omega);have h:al_p=(p:Q)/G (p+1):=by
      dsimp only[al_p];rw[if_pos (by omega),if_pos hsteal]
     have g:be_p=(p:Q)*G (p+3)/2:=by
      dsimp only[be_p];rw[if_pos (by omega)];rw[show 2*m+1-p=p+3 by omega,show m+1-p=2 by omega];norm_num
     have i:D=2\/D=3:=by omega
     rcases i with rfl | rfl
     . have t:p=1:=(by omega);have hc:(24:Q)/17<=al_q:=by
        dsimp only[al_q];rw[if_neg (by omega),h0];rw[div_le_div_iff₀ (by norm_num) (by exact_mod_cast (show 0<2*mp-1 by omega))]
        have:24*(2*mp-1)<=(1+2)*(mp-1)*17:=by omega
        exact_mod_cast this
       have h3:(2:Q)<=be_q:=by rw[t]at k;norm_num at k;linarith
       rw[h,g,t];norm_num;nlinarith
     . have h4:p=2:=(by omega);have hd:(7:Q)/5<=al_q:=by
        dsimp only[al_q];rw[if_neg (by omega),h0];rw[div_le_div_iff₀ (by norm_num) (by exact_mod_cast (show 0<2*mp-1 by omega))]
        have:7*(2*mp-1)<=(1+2)*(mp-1)*5:=by omega
        exact_mod_cast this
       have h3:(2:Q)<=be_q:=by rw[h4]at k;norm_num at k;linarith
       rw[h,g,h4];norm_num;nlinarith
   . have h:al_p=G (p+2)*G (m-p)/G (2*m-p):=by
      dsimp only[al_p];rw[if_pos (by omega),if_neg hsteal]
     have l:al_q=G (D-p+2)*G (mp-(D-p))/G (2*mp-(D-p)):=by
      dsimp only[al_q];rw[if_neg (by omega)]
     by_cases hs1:m-p=1
     . have b:p=D:=(by omega);have r:D-p=0:=(by omega);have w:al_q=1:=by
        rw[l,r];simp only[zero_add,Nat.sub_zero];have v:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp
       have x:al_p=1:=by
        rw[h,hs1,show 2*m-p=p+2 by omega];have hf:G (p+2) ≠ 0:=(by positivity);push_cast;field_simp
       have g:be_p=(D:Q)*G (D+3)/2:=by
        dsimp only[be_p];rw[if_pos (by omega)];rw[show 2*m+1-p=D+3 by omega,show m+1-p=2 by omega,b];norm_num
       rw[x,w,g];have s:(2:Q)<=(D:Q):=(by exact_mod_cast a);push_cast;nlinarith [s,u]
     . have n:2*G (p+2)/G (p+4)<=al_p:=by
        rw[h,div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0<2*m-p by omega))];have h1:2*(2*m-p)<=(m-p)*(p+4):=by
         have hj:2<=m-p:=(by omega);have hg:2*m-p=2*(m-p)+p:=(by omega);nlinarith
        have h2:2*(p+2)*(2*m-p)<=(p+2)*(m-p)*(p+4):=(by nlinarith);exact_mod_cast h2
       have q:G (D-p+2)/3<=al_q:=by
        rw[l,div_le_div_iff₀ (by norm_num) (by (try dsimp[G]);exact_mod_cast (show 0<2*mp-(D-p) by omega))];have h1:2*mp-(D-p)<=3*(mp-(D-p)):=(by omega);have h2:(D-p+2)*(2*mp-(D-p))<=(D-p+2)*(mp-(D-p))*3:=(by nlinarith);exact_mod_cast h2
       have h5:2*(D:Q)<=be_p+be_q:=by
        have:(p:Q)+G (D-p)=(D:Q):=by (try dsimp[G]);exact_mod_cast (show p+(D-p)=D by omega)
        linarith
       have hh:(2:Q)<=al_p+al_q:=by
        by_cases r:D-p=0
        . have w:al_q=1:=by
           rw[l,r];simp only[zero_add,Nat.sub_zero];have v:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp
          have x:(1:Q)<=al_p:=by
           have:(p+4:ℕ)<=2*(p+2):=by omega
           have h1:(1:Q)<=2*G (p+2)/G (p+4):=by
            rw[one_le_div (by positivity)];exact_mod_cast this
           linarith
          linarith
        . have i:D=2\/D=3:=by omega
          rcases i with rfl | rfl
          . have j:p=0\/p=1:=by omega
            rcases j with rfl | rfl<;>(norm_num at n q;linarith)
          . have j:p=0\/p=1\/p=2:=by omega
            rcases j with rfl | rfl | rfl<;>(norm_num at n q;linarith)
       have ha:G (D+1)*G (D+3)/2<=4*(D:Q):=by
        have s:(2:Q)<=(D:Q):=(by exact_mod_cast a);have hi:(D:Q)<=3:=(by exact_mod_cast c);push_cast;nlinarith
       nlinarith
lemma Y3 (u w:ℕ->ℤ)(m mp D:ℕ) (h:2<=D) (i:D<=3) (f:m<=mp) (g:11<=m+mp) (d:∀ p,0<=u p) (b:∀ p,m< p->u p=0) (c:∀ p< m,((p+1:ℕ):ℤ)*((2*m-p:ℕ):ℤ)*u (p+1)= ((p+2:ℕ):ℤ)*((m-p:ℕ):ℤ)*u p) (e:∀ q,0<=w q) (a:∀ q< mp,((q+1:ℕ):ℤ)*((2*mp-q:ℕ):ℤ)*w (q+1)= ((q+2:ℕ):ℤ)*((mp-q:ℕ):ℤ)*w q) : (∑ p∈range (D+1),u p*w (D-p))^2<= 2*(∑ p∈range D,u p*w (D-1 - p))* (∑ p∈range (D+2),u p*w (D+1-p)):=by
 have hf:6<=mp:=by omega
 suffices hQ:((1:Q)/2)*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)) by
  have hZ:((∑ p∈range (D+1),u p*w (D-p):ℤ):Q)^2<=2*((∑ p∈range D,u p*w (D-1 - p):ℤ):Q)*((∑ p∈range (D+2),u p*w (D+1-p):ℤ):Q):=by
   push_cast;linarith
  exact_mod_cast hZ
 by_cases hmD:m< D
 . let t:ℕ->Q:=fun p=>(u p:Q)*(w (D-p):Q);let α:ℕ->Q:=fun p=> if p<=m then (G (D-p+2)*G (mp-(D-p))) /
    (G (D-p+1)*G (2*mp-(D-p))) else 0
   let β:ℕ->Q:=fun p=> if p<=m then (G (D-p)*G (2*mp+1-(D-p))) /
    (G (D-p+1)*G (mp+1-(D-p))) else 0
   have h0:=Gm (range (D+1)) t α β (1/2) (by norm_num)
    (fun p _=> mul_nonneg (by exact_mod_cast d _) (by exact_mod_cast e _))
    (fun p _=> by dsimp only[α];split_ifs<;> positivity)
    (fun p _=> by dsimp only[β];split_ifs<;> positivity)
    (fun p hp hpos=> by
     rw[mem_range]at hp;have j:p<=m:=by
      by_contra hc;push Not at hc
      have:t p=0:=by simp[t,b p hc]
      linarith
     dsimp only[α,β];rw[if_pos j,if_pos j];set q:=D-p;have hh:1<=q:=(by omega);have hi:q<=3:=(by omega);have h1:(3:Q)/4<=((q:Q)*G (q+2))/(G (q+1)^2):=by
      rw[div_le_div_iff₀ (by norm_num) (by positivity)];have h5:3*(q+1)^2<=q*(q+2)*4:=(by nlinarith);have hQ':G (3*(q+1)^2)<=G (q*(q+2)*4):=(by exact_mod_cast h5);push_cast at hQ' ⊢;linarith
     have h2:(3:Q)/4<=G (mp-q)/G (mp+1-q):=by
      rw[div_le_div_iff₀ (by norm_num) (by (try dsimp[G]);exact_mod_cast (show 0< mp+1-q by omega))];exact_mod_cast (show 3*(mp+1-q)<=(mp-q)*4 by omega)
     have h3:(1:Q)<=G (2*mp+1-q)/G (2*mp-q):=by
      rw[one_le_div (by (try dsimp[G]);exact_mod_cast (show 0<2*mp-q by omega))];exact_mod_cast (show 2*mp-q<=2*mp+1-q by omega)
     have h6:(G (q+2)*G (mp-q))/(G (q+1)*G (2*mp-q))*(((q:Q)*G (2*mp+1-q))/(G (q+1)*G (mp+1-q)))=(((q:Q)*G (q+2))/(G (q+1)^2))*(G (mp-q)/G (mp+1-q))*(G (2*mp+1-q)/G (2*mp-q)):=(by ring);rw[h6];have hb:=mul_le_mul h1 h2 (by norm_num) (by positivity);have hg:=mul_le_mul hb h3 (by norm_num) (by positivity)
     linarith)
   have hd:∑ p∈range (D+1),α p*t p<=∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q):=by
    rw[sum_range_succ (n:=D+1)];have s:0<=(u (D+1):Q)*(w (D+1-(D+1)):Q):=mul_nonneg (by exact_mod_cast d _) (by exact_mod_cast e _)
    suffices h6:∑ p∈range (D+1),α p*t p=∑ p∈range (D+1),(u p:Q)*(w (D+1-p):Q) by linarith
    refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[α,t]
    by_cases j:p<=m
    . rw[if_pos j];have y:=Gt a (p:=D-p) (by omega);rw[show D+1-p=D-p+1 by omega,y];ring
    . rw[if_neg j,zero_mul,b p (by omega),Int.cast_zero,zero_mul]
   have he:∑ p∈range (D+1),β p*t p=∑ p∈range D,(u p:Q)*(w (D-1 - p):Q):=by
    rw[sum_range_succ];have s:β D*t D=0:=(by simp[β,show ¬ D<=m by omega]);rw[s,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[β,t]
    by_cases j:p<=m
    . rw[if_pos j];have y:=Ib a (p:=D-p) (by omega) (by omega);rw[show D-p - 1=D-1 - p by omega]at y;rw[y];ring
    . rw[if_neg j,zero_mul,b p (by omega),Int.cast_zero,zero_mul]
   have z:0<=∑ p∈range D,(u p:Q)*(w (D-1 - p):Q):=sum_nonneg fun p _=> mul_nonneg (by exact_mod_cast d _) (by exact_mod_cast e _)
   calc ((1:Q)/2)*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2
         <=(∑ p∈range (D+1),α p*t p)*(∑ p∈range (D+1),β p*t p):=h0
    _<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)):=by
     rw[he];exact mul_le_mul_of_nonneg_right hd z
 . push Not at hmD;let t:ℕ->Q:=fun p=>(u p:Q)*(w (D-p):Q);let al_p:ℕ->Q:=fun p=> if p< m then
    (if m=D/\p=m-1 then (p:Q)/G (p+1)
     else (G (p+2))*G (m-p)/G (2*m-p))
    else 0
   let k:ℕ->Q:=fun p=> (if m=D/\p=m then (G (D-p+2))^2/G (D-p+1)
    else (G (D-p+2)))*G (mp-(D-p))/G (2*mp-(D-p))
   let be_p:ℕ->Q:=fun p=> if 1<=p then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0;let r:ℕ->Q:=fun p=> if p< D then (G (D-p))*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0;have v:G (D+1)*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))=∑ p∈range (D+1),(al_p p+k p)*t p:=by
    rw[O5]
    by_cases hmeq:m=D
    . rw[Oq u w m D (by omega) (by omega)];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[al_p,k,t];have y:=Gt a (p:=D-p) (by omega);have h7:G (D+2-p)=G (D-p+2):=by
       (try dsimp[G]);exact_mod_cast (show D+2-p=D-p+2 by omega)
      by_cases j:p=m
      . rw[if_neg (by omega),if_pos j,if_neg (by omega),if_pos ⟨hmeq,j⟩,zero_add,b (p+1) (by omega),Int.cast_zero,mul_zero,zero_mul,zero_add,show D+1-p=D-p+1 by omega,y,h7];field_simp
      . have l:p< m:=(by omega);have hu:=Gt c l;rw[if_pos l,if_neg j,if_neg (show ¬ (m=D/\p=m) by omega)]
        by_cases hpm1:p=m-1
        . rw[if_pos hpm1,if_pos ⟨hmeq,hpm1⟩,show D+1-p=D-p+1 by omega,hu,y];have e1:2*m-p=p+2:=(by omega);have e2:m-p=1:=(by omega);rw[e1,e2];field_simp;ring
        . rw[if_neg hpm1,if_neg (show ¬ (m=D/\p=m-1) by omega),show D+1-p=D-p+1 by omega,hu,y];field_simp
    . refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[al_p,k,t];have l:p< m:=(by omega);have hu:=Gt c l;have y:=Gt a (p:=D-p) (by omega);rw[if_pos l,if_neg (show ¬ (m=D/\p=m-1) by omega),if_neg (show ¬ (m=D/\p=m) by omega),show D+1-p=D-p+1 by omega,hu,y];field_simp
   have x:G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))=∑ p∈range (D+1),(be_p p+r p)*t p:=by
    rw[Vo];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[be_p,r,t];have h8:(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)=(if 1<=p then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0)*((u p:Q)*(w (D-p):Q)):=by
     split_ifs with hp1
     . rw[Ib c hp1 (by omega)];field_simp
     . ring
    have h9:(if p< D then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)=(if p< D then (G (D-p))*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0)*((u p:Q)*(w (D-p):Q)):=by
     split_ifs with hpD
     . rw[Ib a (p:=D-p) (by omega) (by omega)];field_simp
     . ring
    rw[h8,h9];ring
   have h0:=Gm (range (D+1)) t (fun p=> al_p p+k p) (fun p=> be_p p+r p)
    (G (D+1)*G (D+3)/2) (by positivity)
    (fun p _=> mul_nonneg (by exact_mod_cast d _) (by exact_mod_cast e _))
    (fun p _=> by dsimp only[al_p,k];split_ifs<;> positivity)
    (fun p _=> by dsimp only[be_p,r];split_ifs<;> positivity)
    (fun p hp _=> Y1 m mp D p h i hmD f g (by rw[mem_range]at hp;omega))
   rw[<- v,<- x]at h0;have h4:(0:Q)<G (D+1)*G (D+3):=(by positivity);have ha:(G (D+1)*G (D+3))*(((1:Q)/2)*(∑ p∈range (D+1),t p)^2)<=(G (D+1)*G (D+3))*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=(by linarith);exact le_of_mul_le_mul_left ha h4
lemma Hg (m mp r a:ℕ) (f:4<=r) (c:m<=mp) (i:2*r+1<=m+mp) (g:r<2*m) (h:a<=r) (d:a< m) (e:¬(m<=r/\a=m-1)) :
 let up_a:Q:=G (m-a)*G (m+a+1)/G (m+1-a)
 let up_b:Q:=G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a))
 let dn_a:Q:=if 1<=a then (a:Q)^2*G (m+2-a) /
  (G (m+1-a)*G (m+a)) else 0
 let dn_b:Q:=if a< r then (G (r-a))^2*G (mp+2-(r-a)) /
  (G (mp+1-(r-a))*G (mp+(r-a))) else 0
 (r:Q)^2-1<=(up_a+up_b)*(dn_a+dn_b):=by
 intro up_a up_b dn_a dn_b;set b:=r-a;have hg:a+b=r:=(by omega);have ha:r< mp:=by omega
 by_cases hb0:b=0
 . have h3:a=r:=(by omega);have hc:dn_b=0:=by dsimp only[dn_b];rw[if_neg (by omega)]
   have u:dn_a=(a:Q)^2*G (m+2-a)/(G (m+1-a)*G (m+a)):=by
    dsimp only[dn_a];rw[if_pos (by omega)]
   have v:up_b=(mp:Q):=by
    dsimp only[up_b];rw[show r-a=0 by omega];simp only[Nat.sub_zero,add_zero];have hi:G (mp+1) ≠ 0:=(by positivity);field_simp
   rw[v,u,hc,add_zero];dsimp only[up_a];have h4:(0:Q)<G (m+1-a):=by (try dsimp[G]);exact_mod_cast (show 0< m+1-a by omega)
   have h5:(0:Q)<G (m+a):=by (try dsimp[G]);exact_mod_cast (show 0< m+a by omega)
   have hd:(0:Q)<G (m+1-a)^2*G (m+a):=(by positivity);have he:(G (m-a)*G (m+a+1)/G (m+1-a)+(mp:Q))*((a:Q)^2*G (m+2-a)/(G (m+1-a)*G (m+a)))=((G (m-a)*G (m+a+1)+(mp:Q)*G (m+1-a))*(a:Q)^2*G (m+2-a))/(G (m+1-a)^2*G (m+a)):=by
    field_simp[h4.ne',h5.ne']
   rw[he,le_div_iff₀ hd];have n:=Kj ((a-4:ℕ):ℤ) ((m+1-a - 2:ℕ):ℤ) ((mp-m:ℕ):ℤ)
    (by omega) (by omega) (by omega)
   have l:=R n;have e1:(a:Q)=G (a-4)+4:=by (try dsimp[G]);exact_mod_cast (show (a:ℤ)=((a-4:ℕ):ℤ)+4 by omega)
   have e2:(r:Q)=G (a-4)+4:=by rw[<- h3];exact e1
   have e3:G (m-a)=G (m+1-a - 2)+1:=by (try dsimp[G]);exact_mod_cast (show ((m-a:ℕ):ℤ)=((m+1-a - 2:ℕ):ℤ)+1 by omega)
   have e4:G (m+1-a)=G (m+1-a - 2)+2:=by (try dsimp[G]);exact_mod_cast (show ((m+1-a:ℕ):ℤ)=((m+1-a - 2:ℕ):ℤ)+2 by omega)
   have e5:G (m+2-a)=G (m+1-a - 2)+3:=by (try dsimp[G]);exact_mod_cast (show ((m+2-a:ℕ):ℤ)=((m+1-a - 2:ℕ):ℤ)+3 by omega)
   have e6:G (m+a)=2*G (a-4)+G (m+1-a - 2)+9:=by (try dsimp[G]);exact_mod_cast (show ((m+a:ℕ):ℤ)=2*((a-4:ℕ):ℤ)+((m+1-a - 2:ℕ):ℤ)+9 by omega)
   have e7:G (m+a+1)=2*G (a-4)+G (m+1-a - 2)+10:=by (try dsimp[G]);exact_mod_cast (show ((m+a+1:ℕ):ℤ)=2*((a-4:ℕ):ℤ)+((m+1-a - 2:ℕ):ℤ)+10 by omega)
   have e8:(mp:Q)=G (a-4)+G (m+1-a - 2)+G (mp-m)+5:=by (try dsimp[G]);exact_mod_cast (show (mp:ℤ)=((a-4:ℕ):ℤ)+((m+1-a - 2:ℕ):ℤ)+((mp-m:ℕ):ℤ)+5 by omega)
   rw[<- sub_nonneg,e1,e2,e3,e4,e5,e6,e7,e8];exact O l (by push_cast;ring)
 . have hj:1<=b:=(by omega);set j:ℕ:=m+1-a;set k:ℕ:=mp+1-b;set x:Q:=G (m+a);set y:Q:=G (mp+b);have s:0< x:=by simp only[x];exact_mod_cast (show 0< m+a by omega)
   have t:0< y:=by simp only[y];exact_mod_cast (show 0< mp+b by omega)
   have p:(0:Q)<(j:Q):=(by exact_mod_cast (show 0< j by omega));have q:(0:Q)<(k:Q):=(by exact_mod_cast (show 0< k by omega));have w:up_a=x-2*(a:Q)/(j:Q):=by
    dsimp only[up_a];have e1:G (m-a)=(j:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((m-a:ℕ):ℤ)=(j:ℤ)-1 by omega)
    have e2:G (m+a+1)=x+1:=by simp only[x];push_cast;ring
    have e3:x=2*(a:Q)+(j:Q)-1:=by simp only[x];(try dsimp[G]);exact_mod_cast (show ((m+a:ℕ):ℤ)=2*(a:ℤ)+(j:ℤ)-1 by omega)
    rw[e1,e2];change ((j:Q)-1)*(x+1)/(j:Q)=_;field_simp[p.ne'];linarith
   have z:up_b=y-2*(b:Q)/(k:Q):=by
    dsimp only[up_b];have e1:G (mp-b)=(k:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=(k:ℤ)-1 by omega)
    have e2:G (mp+b+1)=y+1:=by simp only[y];push_cast;ring
    have e3:y=2*(b:Q)+(k:Q)-1:=by simp only[y];(try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=2*(b:ℤ)+(k:ℤ)-1 by omega)
    rw[e1,e2];change ((k:Q)-1)*(y+1)/(k:Q)=_;field_simp[q.ne'];linarith
   have h0:dn_a=(a:Q)^2/x*(1+1/(j:Q)):=by
    dsimp only[dn_a]
    by_cases ha1:1<=a
    . rw[if_pos ha1];have e1:G (m+2-a)=(j:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((m+2-a:ℕ):ℤ)=(j:ℤ)+1 by omega)
      rw[e1];change (a:Q)^2*((j:Q)+1)/((j:Q)*x)=_;field_simp[s.ne',p.ne']
    . rw[if_neg ha1,show a=0 by omega];simp
   have h1:dn_b=(b:Q)^2/y*(1+1/(k:Q)):=by
    dsimp only[dn_b];rw[if_pos (by omega)];have e1:G (mp+2-b)=(k:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((mp+2-b:ℕ):ℤ)=(k:ℤ)+1 by omega)
    rw[e1];change (b:Q)^2*((k:Q)+1)/((k:Q)*y)=_;field_simp[t.ne',q.ne']
   have hh:(r:Q)=(a:Q)+(b:Q):=by (try dsimp[G]);exact_mod_cast hg.symm
   have h2:(up_a+up_b)*(dn_a+dn_b)-((r:Q)^2-1)=((a:Q)*y-(b:Q)*x)^2/(x*y)+((x+y)*((j:Q)*(k:Q))*((a:Q)^2*y*(k:Q)+(b:Q)^2*x*(j:Q))+x*y*(j:Q)^2*(k:Q)^2 -
    (2*(a:Q)*(k:Q)+2*(b:Q)*(j:Q))*((a:Q)^2*y*(k:Q)*((j:Q)+1)+(b:Q)^2*x*(j:Q)*((k:Q)+1))) /
    (x*y*(j:Q)^2*(k:Q)^2):=by
    rw[w,z,h0,h1,hh];field_simp[s.ne',t.ne',p.ne',q.ne'];ring
   suffices hnum_nn:0<=(x+y)*((j:Q)*(k:Q))*((a:Q)^2*y*(k:Q)+(b:Q)^2*x*(j:Q))+x*y*(j:Q)^2*(k:Q)^2 -
    (2*(a:Q)*(k:Q)+2*(b:Q)*(j:Q))*((a:Q)^2*y*(k:Q)*((j:Q)+1)+(b:Q)^2*x*(j:Q)*((k:Q)+1)) by
    have hf:0<=((a:Q)*y-(b:Q)*x)^2/(x*y):=(by positivity);have hb:0<=_/(x*y*(j:Q)^2*(k:Q)^2):=div_nonneg hnum_nn (by positivity);linarith [h2]
   have h6:x=2*(a:Q)+(j:Q)-1:=by simp only[x];(try dsimp[G]);exact_mod_cast (show ((m+a:ℕ):ℤ)=2*(a:ℤ)+(j:ℤ)-1 by omega)
   have h7:y=2*(b:Q)+(k:Q)-1:=by simp only[y];(try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=2*(b:ℤ)+(k:ℤ)-1 by omega)
   rw[h6,h7]
   by_cases hI:b+2<=j
   . have n:=X7 (a:ℤ) ((b-1:ℕ):ℤ) ((j-b - 2:ℕ):ℤ)
      ((mp-m:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
     have l:=R n;have eb:(b:Q)=G (b-1)+1:=by (try dsimp[G]);exact_mod_cast (show (b:ℤ)=((b-1:ℕ):ℤ)+1 by omega)
     have h8:(j:Q)=G (b-1)+G (j-b - 2)+3:=by (try dsimp[G]);exact_mod_cast (show (j:ℤ)=((b-1:ℕ):ℤ)+((j-b - 2:ℕ):ℤ)+3 by omega)
     have h9:(k:Q)=(a:Q)+G (j-b - 2)+G (mp-m)+2:=by (try dsimp[G]);exact_mod_cast (show (k:ℤ)=(a:ℤ)+((j-b - 2:ℕ):ℤ)+((mp-m:ℕ):ℤ)+2 by omega)
     rw[eb,h8,h9];exact O l (by push_cast;ring)
   . have n:=Kk (a:ℤ) ((j-3:ℕ):ℤ) ((b+1-j:ℕ):ℤ)
      ((m+mp-2*r-1:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
     have l:=R n;have h8:(j:Q)=G (j-3)+3:=by (try dsimp[G]);exact_mod_cast (show (j:ℤ)=((j-3:ℕ):ℤ)+3 by omega)
     have eb:(b:Q)=G (j-3)+G (b+1-j)+2:=by (try dsimp[G]);exact_mod_cast (show (b:ℤ)=((j-3:ℕ):ℤ)+((b+1-j:ℕ):ℤ)+2 by omega)
     have h9:(k:Q)=(a:Q)+G (b+1-j)+G (m+mp-2*r-1)+2:=by (try dsimp[G]);exact_mod_cast (show (k:ℤ)=(a:ℤ)+((b+1-j:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+2 by omega)
     rw[eb,h8,h9];exact O l (by push_cast;ring)
lemma K4 (m mp r a:ℕ) (d:4<=r) (c:m<=mp) (g:2*r+1<=m+mp) (e:r<2*m) (f:a<=r) (h:a<=m) :
 let up_a:Q:=if a< m then
  (if m<=r/\a=m-1 then (a:Q)
   else (G (m-a))*G (m+a+1)/G (m+1-a)) else 0
 let up_b:Q:=(if m<=r/\a=m then (G (r-a+2))/G (r-a+1) else 1)*(G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a)))
 let dn_a:Q:=if 1<=a then (a:Q)^2*G (m+2-a) /
  (G (m+1-a)*G (m+a)) else 0
 let dn_b:Q:=if a< r then (G (r-a))^2*G (mp+2-(r-a)) /
  (G (mp+1-(r-a))*G (mp+(r-a))) else 0
 (r:Q)^2-1<=(up_a+up_b)*(dn_a+dn_b):=by
 intro up_a up_b dn_a dn_b;set b:=r-a;have h5:a+b=r:=(by omega);have u:r< mp:=by omega
 by_cases ham_eq:a=m
 . have h3:m<=r:=(by omega);have v:up_a=0:=by dsimp only[up_a];rw[if_neg (by omega)]
   have z:0<=dn_b:=by dsimp only[dn_b];split_ifs<;> positivity
   have k:up_b=G (b+2)*G (mp-b)*G (mp+b+1) /
    (G (b+1)*G (mp+1-b)):=by
    dsimp only[up_b];rw[if_pos ⟨h3,ham_eq⟩];ring
   have l:dn_a=(m:Q):=by
    dsimp only[dn_a];rw[if_pos (by omega)];rw[ham_eq,show m+2-m=2 by omega,show m+1-m=1 by omega,show m+m=2*m by omega];have h6:(m:Q) ≠ 0:=(by exact_mod_cast (show m ≠ 0 by omega));push_cast;field_simp
   have h0:0<=up_b:=by dsimp only[up_b];split_ifs<;> positivity
   suffices hprod:(r:Q)^2-1<=up_b*dn_a by rw[v,zero_add];nlinarith
   rw[k,l];have p:(0:Q)<G (b+1)*G (mp+1-b):=by
    have:0< mp+1-b:=by omega
    positivity
   rw[div_mul_eq_mul_div,le_div_iff₀ p];have j:=Yk (b:ℤ) ((2*m-r - 1:ℕ):ℤ) ((m+mp-2*r-1:ℕ):ℤ)
    (by omega) (by omega) (by omega)
   have i:=R j;have e1:(m:Q)=(b:Q)+G (2*m-r - 1)+1:=by (try dsimp[G]);exact_mod_cast (show (m:ℤ)=(b:ℤ)+((2*m-r - 1:ℕ):ℤ)+1 by omega)
   have e2:(r:Q)=2*(b:Q)+G (2*m-r - 1)+1:=by (try dsimp[G]);exact_mod_cast (show (r:ℤ)=2*(b:ℤ)+((2*m-r - 1:ℕ):ℤ)+1 by omega)
   have e3:G (mp-b)=2*(b:Q)+G (2*m-r - 1)+G (m+mp-2*r-1)+2:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=2*(b:ℤ)+((2*m-r - 1:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+2 by omega)
   have e4:G (mp+1-b)=2*(b:Q)+G (2*m-r - 1)+G (m+mp-2*r-1)+3:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-b:ℕ):ℤ)=2*(b:ℤ)+((2*m-r - 1:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+3 by omega)
   have s:G (mp+b+1)=4*(b:Q)+G (2*m-r - 1)+G (m+mp-2*r-1)+3:=by (try dsimp[G]);exact_mod_cast (show ((mp+b+1:ℕ):ℤ)=4*(b:ℤ)+((2*m-r - 1:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+3 by omega)
   rw[<- sub_nonneg,e1,e2,e3,e4,s];exact O i (by push_cast;ring)
 . by_cases hL2b:m<=r/\a=m-1
   . have h7:1<=b:=(by omega);have n:up_a=G (m-1):=by
      dsimp only[up_a];rw[if_pos (by omega),if_pos hL2b,hL2b.2]
     have k:up_b=G (mp-b)*G (mp+b+1)/G (mp+1-b):=by
      dsimp only[up_b];rw[if_neg (by omega),one_mul]
     have l:dn_a=3*G (m-1)^2/(2*G (2*m-1)):=by
      dsimp only[dn_a];rw[if_pos (by omega),hL2b.2];rw[show m+2-(m-1)=3 by omega,show m+1-(m-1)=2 by omega,show m+(m-1)=2*m-1 by omega];push_cast;ring
     have h2:(b:Q)^2/G (mp+b)<=dn_b:=by
      dsimp only[dn_b];rw[if_pos (by omega)];have h1:(1:Q)<=G (mp+2-b)/G (mp+1-b):=by
       rw[one_le_div (by (try dsimp[G]);exact_mod_cast (show 0< mp+1-b by omega))];exact_mod_cast (show mp+1-b<=mp+2-b by omega)
      have h4:(b:Q)^2*G (mp+2-b)/(G (mp+1-b)*G (mp+b))=((b:Q)^2/G (mp+b))*(G (mp+2-b)/G (mp+1-b)):=(by ring);rw[h4];nlinarith [show (0:Q)<=(b:Q)^2/G (mp+b) by positivity]
     have t:0<=up_a+up_b:=by dsimp only[up_a,up_b];split_ifs<;> positivity
     suffices hmain:(r:Q)^2-1<=(G (m-1)+G (mp-b)*G (mp+b+1)/G (mp+1-b))*(3*G (m-1)^2/(2*G (2*m-1))+(b:Q)^2/G (mp+b)) by
      rw[n,k]at t ⊢;rw[l];nlinarith
     have h8:(0:Q)<G (mp+1-b):=by (try dsimp[G]);exact_mod_cast (show 0< mp+1-b by omega)
     have h9:(0:Q)<G (2*m-1):=by (try dsimp[G]);exact_mod_cast (show 0<2*m-1 by omega)
     have ha:(0:Q)<G (mp+b):=by (try dsimp[G]);exact_mod_cast (show 0< mp+b by omega)
     have p:(0:Q)<2*G (2*m-1)*G (mp+1-b)*G (mp+b):=by positivity
     suffices hnum:((r:Q)^2-1)*(2*G (2*m-1)*G (mp+1-b)*G (mp+b))<=(G (m-1)*G (mp+1-b)+G (mp-b)*G (mp+b+1))*(3*G (m-1)^2*G (mp+b)+2*G (2*m-1)*(b:Q)^2) by
      have w:(G (m-1)+G (mp-b)*G (mp+b+1)/G (mp+1-b))*(3*G (m-1)^2/(2*G (2*m-1))+(b:Q)^2/G (mp+b))=((G (m-1)*G (mp+1-b)+G (mp-b)*G (mp+b+1))*(3*G (m-1)^2*G (mp+b)+2*G (2*m-1)*(b:Q)^2)) /
       (2*G (2*m-1)*G (mp+1-b)*G (mp+b)):=by
       field_simp
      rw[w,le_div_iff₀ p];exact hnum
     by_cases hb1':b=1
     . have j:=Kg ((m-4:ℕ):ℤ) ((m+mp-2*r-1:ℕ):ℤ) (by omega) (by omega);have i:=R j;have e1:G (m-1)=G (m-4)+4-1:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=((m-4:ℕ):ℤ)+4-1 by omega)
       have e2:G (2*m-1)=2*(G (m-4)+4)-1:=by (try dsimp[G]);exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*(((m-4:ℕ):ℤ)+4)-1 by omega)
       have e3:(r:Q)=G (m-4)+4:=by (try dsimp[G]);exact_mod_cast (show (r:ℤ)=((m-4:ℕ):ℤ)+4 by omega)
       have e4:G (mp-b)=G (m-4)+G (m+mp-2*r-1)+5-1:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=((m-4:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+5-1 by omega)
       have s:G (mp+1-b)=G (m-4)+G (m+mp-2*r-1)+5+0:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-b:ℕ):ℤ)=((m-4:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+5+0 by omega)
       have x:G (mp+b)=G (m-4)+G (m+mp-2*r-1)+5+1:=by (try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=((m-4:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+5+1 by omega)
       have y:G (mp+b+1)=G (m-4)+G (m+mp-2*r-1)+5+2:=by (try dsimp[G]);exact_mod_cast (show ((mp+b+1:ℕ):ℤ)=((m-4:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+5+2 by omega)
       rw[<- sub_nonneg,e1,e2,e3,e4,s,x,y,hb1'];exact O i (by push_cast;ring)
     . by_cases hb2':b=2
       . have j:=Kh ((m-3:ℕ):ℤ) ((m+mp-2*r-1:ℕ):ℤ) (by omega) (by omega);have i:=R j;have e1:G (m-1)=G (m-3)+3-1:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=((m-3:ℕ):ℤ)+3-1 by omega)
         have e2:G (2*m-1)=2*(G (m-3)+3)-1:=by (try dsimp[G]);exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*(((m-3:ℕ):ℤ)+3)-1 by omega)
         have e3:(r:Q)=G (m-3)+4:=by (try dsimp[G]);exact_mod_cast (show (r:ℤ)=((m-3:ℕ):ℤ)+4 by omega)
         have e4:G (mp-b)=G (m-3)+G (m+mp-2*r-1)+6-2:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=((m-3:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+6-2 by omega)
         have s:G (mp+1-b)=G (m-3)+G (m+mp-2*r-1)+6+(-1:Q):=by (try dsimp[G]);exact_mod_cast (show ((mp+1-b:ℕ):ℤ)=((m-3:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+6+(-1) by omega)
         have x:G (mp+b)=G (m-3)+G (m+mp-2*r-1)+6+2:=by (try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=((m-3:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+6+2 by omega)
         have y:G (mp+b+1)=G (m-3)+G (m+mp-2*r-1)+6+3:=by (try dsimp[G]);exact_mod_cast (show ((mp+b+1:ℕ):ℤ)=((m-3:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+6+3 by omega)
         rw[<- sub_nonneg,e1,e2,e3,e4,s,x,y,hb2'];exact O i (by push_cast;ring)
       . have j:=Ki ((b-3:ℕ):ℤ) ((m-b:ℕ):ℤ) ((m+mp-2*r-1:ℕ):ℤ)
          (by omega) (by omega) (by omega)
         have i:=R j;have e0:(b:Q)=G (b-3)+3:=by (try dsimp[G]);exact_mod_cast (show (b:ℤ)=((b-3:ℕ):ℤ)+3 by omega)
         have e1:G (m-1)=G (b-3)+G (m-b)+2:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+2 by omega)
         have e2:G (2*m-1)=2*G (b-3)+2*G (m-b)+5:=by (try dsimp[G]);exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*((b-3:ℕ):ℤ)+2*((m-b:ℕ):ℤ)+5 by omega)
         have e3:(r:Q)=2*G (b-3)+G (m-b)+5:=by (try dsimp[G]);exact_mod_cast (show (r:ℤ)=2*((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+5 by omega)
         have e4:G (mp-b)=2*G (b-3)+G (m-b)+G (m+mp-2*r-1)+5:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=2*((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+5 by omega)
         have s:G (mp+1-b)=2*G (b-3)+G (m-b)+G (m+mp-2*r-1)+6:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-b:ℕ):ℤ)=2*((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+6 by omega)
         have x:G (mp+b)=4*G (b-3)+G (m-b)+G (m+mp-2*r-1)+11:=by (try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=4*((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+11 by omega)
         have y:G (mp+b+1)=4*G (b-3)+G (m-b)+G (m+mp-2*r-1)+12:=by (try dsimp[G]);exact_mod_cast (show ((mp+b+1:ℕ):ℤ)=4*((b-3:ℕ):ℤ)+((m-b:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+12 by omega)
         rw[<- sub_nonneg,e0,e1,e2,e3,e4,s,x,y];exact O i (by push_cast;ring)
   . have q:a< m:=(by omega);have n:up_a=G (m-a)*G (m+a+1)/G (m+1-a):=by
      dsimp only[up_a];rw[if_pos q,if_neg hL2b]
     have k:up_b=G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a)):=by
      dsimp only[up_b];rw[if_neg (by omega),one_mul]
     rw[n,k];exact Hg m mp r a d c g e f q hL2b
lemma K5 (m mp r a:ℕ) (c:4<=r) (_hmmp:m<=mp) (f:2*r+1<=m+mp) (d:2*m<=r) (e:a<=m) : G (r-1)/G (r+1)<= ((G (mp-(r-a))*G (mp+(r-a)+1)) / (G (mp+1-(r-a))*G (r-a+1)))* ((G (r-a)*G (mp+2-(r-a))) / (G (mp+1-(r-a))*G (mp+(r-a)))):=by
 set b:=r-a;have i:(0:Q)<(G (mp+1-b)*G (b+1))*(G (mp+1-b)*G (mp+b)):=by
  have:0< mp+1-b:=by omega
  have:0< mp+b:=by omega
  positivity
 rw[div_mul_div_comm,div_le_div_iff₀ (by positivity) i];have h:=A9 (a:ℤ) ((m-a:ℕ):ℤ) ((r-2*m:ℕ):ℤ)
  ((m+mp-2*r-1:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
 have g:=R h;have j:G (r-1)=2*((a:Q)+G (m-a))+G (r-2*m)-1:=by (try dsimp[G]);exact_mod_cast (show ((r-1:ℕ):ℤ)=2*((a:ℤ)+((m-a:ℕ):ℤ))+((r-2*m:ℕ):ℤ)-1 by omega)
 have k:G (r+1)=2*((a:Q)+G (m-a))+G (r-2*m)+1:=by (try dsimp[G]);exact_mod_cast (show ((r+1:ℕ):ℤ)=2*((a:ℤ)+((m-a:ℕ):ℤ))+((r-2*m:ℕ):ℤ)+1 by omega)
 have l:G (b)=(a:Q)+2*G (m-a)+G (r-2*m):=by (try dsimp[G]);exact_mod_cast (show (b:ℤ)=(a:ℤ)+2*((m-a:ℕ):ℤ)+((r-2*m:ℕ):ℤ) by omega)
 have n:G (b+1)=(a:Q)+2*G (m-a)+G (r-2*m)+1:=by (try dsimp[G]);exact_mod_cast (show ((b+1:ℕ):ℤ)=(a:ℤ)+2*((m-a:ℕ):ℤ)+((r-2*m:ℕ):ℤ)+1 by omega)
 have p:G (mp-b)=2*(a:Q)+G (m-a)+G (r-2*m)+G (m+mp-2*r-1)+1:=by (try dsimp[G]);exact_mod_cast (show ((mp-b:ℕ):ℤ)=2*(a:ℤ)+((m-a:ℕ):ℤ)+((r-2*m:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+1 by omega)
 have q:G (mp+1-b)=2*(a:Q)+G (m-a)+G (r-2*m)+G (m+mp-2*r-1)+2:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-b:ℕ):ℤ)=2*(a:ℤ)+((m-a:ℕ):ℤ)+((r-2*m:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+2 by omega)
 have s:G (mp+2-b)=2*(a:Q)+G (m-a)+G (r-2*m)+G (m+mp-2*r-1)+3:=by (try dsimp[G]);exact_mod_cast (show ((mp+2-b:ℕ):ℤ)=2*(a:ℤ)+((m-a:ℕ):ℤ)+((r-2*m:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+3 by omega)
 have t:G (mp+b)=4*(a:Q)+5*G (m-a)+3*G (r-2*m)+G (m+mp-2*r-1)+1:=by (try dsimp[G]);exact_mod_cast (show ((mp+b:ℕ):ℤ)=4*(a:ℤ)+5*((m-a:ℕ):ℤ)+3*((r-2*m:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+1 by omega)
 have u:G (mp+b+1)=4*(a:Q)+5*G (m-a)+3*G (r-2*m)+G (m+mp-2*r-1)+2:=by (try dsimp[G]);exact_mod_cast (show ((mp+b+1:ℕ):ℤ)=4*(a:ℤ)+5*((m-a:ℕ):ℤ)+3*((r-2*m:ℕ):ℤ)+((m+mp-2*r-1:ℕ):ℤ)+2 by omega)
 rw[<- sub_nonneg,j,k,l,n,p,q,s,t,u];exact O g (by push_cast;ring)
lemma Y4 (f g:ℕ->ℤ)(m mp r:ℕ) (k:4<=r) (j:m<=mp) (l:2*r+1<=m+mp) (e:∀ a,0<=f a) (c:∀ a,m< a->f a=0) (i:∀ a< m,((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*f (a+1)= ((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*f a) (h:∀ b,0<=g b) (d:∀ b< mp,((mp+1-b:ℕ):ℤ)*((b+1:ℕ):ℤ)*g (b+1)= ((mp-b:ℕ):ℤ)*((mp+b+1:ℕ):ℤ)*g b) : ((r-1:ℕ):ℤ)*(∑ a∈range (r+1),f a*g (r-a))^2<= ((r+1:ℕ):ℤ)*(∑ a∈range r,f a*g (r-1 - a))* (∑ a∈range (r+2),f a*g (r+1-a)):=by
 have h9:r< mp:=by omega
 suffices hQ:(G (r-1)/G (r+1))*(∑ a∈range (r+1),(f a:Q)*(g (r-a):Q))^2<=(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q)) by
  have w:G (r-1)*(∑ a∈range (r+1),(f a:Q)*(g (r-a):Q))^2<=G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))*(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q)):=by
   have hb:(0:Q)<G (r+1):=by positivity
   have:=mul_le_mul_of_nonneg_left hQ hb.le
   rw[<- mul_assoc,mul_div_cancel₀ _ hb.ne']at this;linarith
  have hZ:(((r-1:ℕ):ℤ):Q)*((∑ a∈range (r+1),f a*g (r-a):ℤ):Q)^2<=(((r+1:ℕ):ℤ):Q)*((∑ a∈range r,f a*g (r-1 - a):ℤ):Q)*((∑ a∈range (r+2),f a*g (r+1-a):ℤ):Q):=by
   push_cast at w ⊢;linarith
  exact_mod_cast hZ
 by_cases hL1:2*m<=r
 . let t:ℕ->Q:=fun a=>(f a:Q)*(g (r-a):Q);let α:ℕ->Q:=fun a=> if a<=m then (G (mp-(r-a))*G (mp+(r-a)+1)) /
    (G (mp+1-(r-a))*G (r-a+1)) else 0
   let β:ℕ->Q:=fun a=> if a<=m then (G (r-a)*G (mp+2-(r-a))) /
    (G (mp+1-(r-a))*G (mp+(r-a))) else 0
   have h6:=Gm (range (r+1)) t α β (G (r-1)/G (r+1))
    (by positivity)
    (fun a _=> mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _))
    (fun a _=> by dsimp only[α];split_ifs<;> positivity)
    (fun a _=> by dsimp only[β];split_ifs<;> positivity)
    (fun a ha hpos=> by
     rw[mem_range]at ha;have p:a<=m:=by
      by_contra hc;push Not at hc
      have:t a=0:=by simp[t,c a hc]
      linarith
     dsimp only[α,β];rw[if_pos p,if_pos p]
     exact K5 m mp r a k j l hL1 p)
   have hi:∑ a∈range (r+1),α a*t a<=∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q):=by
    rw[sum_range_succ (n:=r+1)];have x:0<=(f (r+1):Q)*(g (r+1-(r+1)):Q):=mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _)
    suffices heq:∑ a∈range (r+1),α a*t a=∑ a∈range (r+1),(f a:Q)*(g (r+1-a):Q) by linarith
    refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[α,t]
    by_cases p:a<=m
    . rw[if_pos p];have hg:=Ia d (a:=r-a) (by omega);rw[show r+1-a=r-a+1 by omega,hg];ring
    . rw[if_neg p,zero_mul,c a (by omega),Int.cast_zero,zero_mul]
   have hj:∑ a∈range (r+1),β a*t a=∑ a∈range r,(f a:Q)*(g (r-1 - a):Q):=by
    rw[sum_range_succ];have x:β r*t r=0:=(by simp[β,show ¬ r<=m by omega]);rw[x,add_zero];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[β,t]
    by_cases p:a<=m
    . rw[if_pos p];have hg:=Is d (a:=r-a) (by omega) (by omega);rw[show r-a - 1=r-1 - a by omega]at hg;rw[hg];ring
    . rw[if_neg p,zero_mul,c a (by omega),Int.cast_zero,zero_mul]
   have h3:0<=∑ a∈range r,(f a:Q)*(g (r-1 - a):Q):=sum_nonneg fun a _=> mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _)
   calc (G (r-1)/G (r+1))*(∑ a∈range (r+1),t a)^2
         <=(∑ a∈range (r+1),α a*t a)*(∑ a∈range (r+1),β a*t a):=h6
    _<=(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q)):=by
     rw[hj];exact mul_le_mul_of_nonneg_right hi h3
 . push Not at hL1;let t:ℕ->Q:=fun a=>(f a:Q)*(g (r-a):Q);let q:ℕ->Q:=fun a=> if a< m then
    (if m<=r/\a=m-1 then (a:Q)
     else (G (m-a))*G (m+a+1)/G (m+1-a))
    else 0
   let s:ℕ->Q:=fun a=> if a<=m then
    (if m<=r/\a=m then (G (r-a+2))/G (r-a+1) else 1)*
    (G (mp-(r-a))*G (mp+(r-a)+1)/G (mp+1-(r-a)))
    else 0
   let u:ℕ->Q:=fun a=> if 1<=a/\a<=m then (a:Q)^2*G (m+2-a) /
    (G (m+1-a)*G (m+a)) else 0
   let v:ℕ->Q:=fun a=> if a< r/\a<=m then (G (r-a))^2*G (mp+2-(r-a)) /
    (G (mp+1-(r-a))*G (mp+(r-a))) else 0
   have y:G (r+1)*(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))=∑ a∈range (r+1),(q a+s a)*t a:=by
    rw[O5]
    by_cases hmr:m<=r
    . rw[Oq f g m r (by omega) hmr];refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[q,s,t]
      by_cases p:a<=m
      . have hg:=Ia d (a:=r-a) (by omega);have hd:G (r+2-a)=G (r-a+2):=by
         (try dsimp[G]);exact_mod_cast (show r+2-a=r-a+2 by omega)
        by_cases heq:a=m
        . rw[if_neg (by omega),if_pos heq,if_neg (by omega),if_pos p,if_pos ⟨hmr,heq⟩,zero_add,c (a+1) (by omega),Int.cast_zero,mul_zero,zero_mul,zero_add,show r+1-a=r-a+1 by omega,hg,hd];field_simp
        . have z:a< m:=(by omega);have hf:=Ia i z;rw[if_neg heq,if_pos z,if_pos p,if_neg (show ¬ (m<=r/\a=m) by omega),one_mul]
          by_cases hm1:a=m-1
          . rw[if_pos hm1,if_pos ⟨hmr,hm1⟩,show r+1-a=r-a+1 by omega,hf,hg];have e1:m-a=1:=(by omega);have e2:m+a+1=2*(a+1):=(by omega);have e3:m+1-a=2:=(by omega);rw[e1,e2,e3];push_cast;field_simp
          . rw[if_neg hm1,if_neg (show ¬ (m<=r/\a=m-1) by omega),show r+1-a=r-a+1 by omega,hf,hg];field_simp
      . rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg p,c a (by omega),c (a+1) (by omega),Int.cast_zero];ring
    . refine sum_congr rfl fun a ha=> ?_;rw[mem_range]at ha;dsimp only[q,s,t];have z:a< m:=(by omega);have hf:=Ia i z;have hg:=Ia d (a:=r-a) (by omega);rw[if_pos z,if_neg (show ¬ (m<=r/\a=m-1) by omega),if_pos (by omega),if_neg (show ¬ (m<=r/\a=m) by omega),one_mul,show r+1-a=r-a+1 by omega,hf,hg];field_simp
   have h0:∑ a∈range (r+1),(u a+v a)*t a<=G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q)):=by
    rw[Uk];refine sum_le_sum fun a ha=> ?_;rw[mem_range]at ha;dsimp only[u,v,t]
    by_cases p:a<=m
    . have he:(if 1<=a then (a:Q)*(f (a-1):Q)*(g (r-a):Q) else 0)=(if 1<=a/\a<=m then (a:Q)^2*G (m+2-a) /
       (G (m+1-a)*G (m+a)) else 0)*((f a:Q)*(g (r-a):Q)):=by
       by_cases ha1:1<=a
       . rw[if_pos ha1,if_pos ⟨ha1,p⟩,Is i ha1 p];ring
       . rw[if_neg ha1,if_neg (by omega),zero_mul]
      have hh:(if a< r then (G (r-a))*(f a:Q)*(g (r-a - 1):Q) else 0)=(if a< r/\a<=m then (G (r-a))^2*G (mp+2-(r-a)) /
       (G (mp+1-(r-a))*G (mp+(r-a))) else 0)*((f a:Q)*(g (r-a):Q)):=by
       by_cases har:a< r
       . rw[if_pos har,if_pos ⟨har,p⟩,Is d (a:=r-a) (by omega) (by omega)];ring
       . rw[if_neg har,if_neg (by omega),zero_mul]
      rw[he,hh];linarith
    . rw[if_neg (by omega),if_neg (by omega),add_zero,zero_mul];have h1:0<=if 1<=a then (a:Q)*(f (a-1):Q)*(g (r-a):Q) else 0:=by
       split_ifs
       . exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast e _)) (by exact_mod_cast h _)
       . exact le_rfl
      have h2:0<=if a< r then (G (r-a))*(f a:Q)*(g (r-a - 1):Q) else 0:=by
       split_ifs
       . exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast e _)) (by exact_mod_cast h _)
       . exact le_rfl
      linarith
   have h6:=Gm (range (r+1)) t (fun a=> q a+s a) (fun a=> u a+v a)
    ((r:Q)^2-1) (by
     have hl:(4:Q)<=(r:Q):=by exact_mod_cast k
     nlinarith)
    (fun a _=> mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _))
    (fun a _=> by dsimp only[q,s];split_ifs<;> positivity)
    (fun a _=> by dsimp only[u,v];split_ifs<;> positivity)
    (fun a ha hpos=> by
     rw[mem_range]at ha;have p:a<=m:=by
      by_contra hc;push Not at hc
      have:t a=0:=by simp[t,c a hc]
      linarith
     have hk:=K4 m mp r a k j l hL1 (by omega) p;dsimp only[q,s,u,v];rw[if_pos p]
     have e1:(if 1<=a/\a<=m then (a:Q)^2*G (m+2-a) /
      (G (m+1-a)*G (m+a)) else 0)=
      (if 1<=a then (a:Q)^2*G (m+2-a) /
      (G (m+1-a)*G (m+a)) else 0):=by simp[p]
     have e2:(if a< r/\a<=m then (G (r-a))^2*G (mp+2-(r-a)) /
      (G (mp+1-(r-a))*G (mp+(r-a))) else 0)=
      (if a< r then (G (r-a))^2*G (mp+2-(r-a)) /
      (G (mp+1-(r-a))*G (mp+(r-a))) else 0):=by simp[p]
     rw[e1,e2];exact hk)
   have h4:0<=∑ a∈range (r+1),(q a+s a)*t a:=sum_nonneg fun a _=> mul_nonneg (by dsimp only[q,s];split_ifs<;> positivity)
    (mul_nonneg (by exact_mod_cast e _) (by exact_mod_cast h _))
   have h7:((r:Q)^2-1)*(∑ a∈range (r+1),t a)^2<=(G (r+1)*(∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q)))*(G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))):=by
    calc ((r:Q)^2-1)*(∑ a∈range (r+1),t a)^2
          <=(∑ a∈range (r+1),(q a+s a)*t a)*(∑ a∈range (r+1),(u a+v a)*t a):=h6
     _<=(∑ a∈range (r+1),(q a+s a)*t a)*(G (r+1)*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))):=mul_le_mul_of_nonneg_left h0 h4
     _=_:=by rw[y]
   have h5:(0:Q)<G (r+1)^2:=(by positivity);have w:G (r+1)^2*((G (r-1)/G (r+1))*(∑ a∈range (r+1),t a)^2)<=G (r+1)^2*((∑ a∈range (r+2),(f a:Q)*(g (r+1-a):Q))*(∑ a∈range r,(f a:Q)*(g (r-1 - a):Q))):=by
    have h8:G (r+1)^2*(G (r-1)/G (r+1))=(r:Q)^2-1:=by
     have e1:G (r-1)=(r:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((r-1:ℕ):ℤ)=(r:ℤ)-1 by omega)
     rw[e1];push_cast;field_simp;ring
    calc (G (r+1))^2*((G (r-1)/G (r+1))*(∑ a∈range (r+1),t a)^2)
          =((r:Q)^2-1)*(∑ a∈range (r+1),t a)^2:=by rw[<- mul_assoc,h8]
     _<=_:=by linarith [h7]
   exact le_of_mul_le_mul_left w h5
lemma Ii {a b c x lo hi:Q} (h:a<=0) (e:lo<=x) (f:x<=hi) (d:0<=a*lo^2+b*lo+c) (g:0<=a*hi^2+b*hi+c) : 0<=a*x^2+b*x+c:=by
 by_cases heq:lo=hi
 . subst heq;have k:x=lo:=(by linarith);rw[k];exact d
 . have i:0< hi-lo:=by
    have:=lt_of_le_of_ne (by linarith) heq
    linarith
   have j:(hi-lo)*(a*x^2+b*x+c)=(hi-x)*(a*lo^2+b*lo+c)+(x-lo)*(a*hi^2+b*hi+c)+(-a)*(hi-lo)*(x-lo)*(hi-x):=(by ring);have l:0<=(hi-x)*(a*lo^2+b*lo+c):=mul_nonneg (by linarith) d;have m:0<=(x-lo)*(a*hi^2+b*hi+c):=mul_nonneg (by linarith) g;have n:0<=(-a)*(hi-lo)*(x-lo)*(hi-x):=mul_nonneg (mul_nonneg (mul_nonneg (by linarith) i.le) (by linarith)) (by linarith);nlinarith
lemma Ro (N i j:ℕ)(X:Q) (hi:i< N) (b:j< N) (a:i ≠ j) : ∑ p∈range N,(if p=i then X else if p=j then -X else 0)=0:=by
 have c:∀ p∈range N,(if p=i then X else if p=j then -X else 0)=(if p=i then X else 0)+(if p=j then -X else 0):=by
  intro p _;split_ifs with h1 h2
  . exfalso;exact a (h1.symm.trans h2)
  . ring
  . ring
  . ring
 rw[sum_congr rfl c,sum_add_distrib];rw[sum_ite_eq' (range N) i (fun _=> X),sum_ite_eq' (range N) j (fun _=> -X)];rw[if_pos (mem_range.mpr hi),if_pos (mem_range.mpr b)];ring
lemma Hh (m mp D p:ℕ) (b:4<=D) (a:m<=mp) (c:2*D<=m+mp) (d:3*m<=2*D) (e:p<=m) : 1-15/G (D+2)^2-5/G (m+mp+7)<= ((G (D-p+2)*G (mp-(D-p))) / (G (D-p+1)*G (2*mp-(D-p))))* ((G (D-p)*G (2*mp+1-(D-p))) / (G (D-p+1)*G (mp+1-(D-p)))):=by
 set q:=D-p;have he:4*D<=3*mp:=(by omega);have hd:6<=mp:=(by omega);have hf:2*m<=mp:=(by omega);have h0:D<=3*q:=(by omega);have h1:q<=D:=(by omega);have n:0< mp+1-q:=(by omega);have k:0<2*mp-q:=(by omega);have j:(0:Q)<G (q+1):=(by positivity);have h:(0:Q)<G (mp+1-q):=by (try dsimp[G]);exact_mod_cast n
 have g:(0:Q)<G (2*mp-q):=by (try dsimp[G]);exact_mod_cast k
 have w:(0:Q)<G (D+2):=(by positivity);have z:(0:Q)<G (m+mp+7):=(by positivity);have i :
  ((G (q+2)*G (mp-q))/(G (q+1)*G (2*mp-q)))*
  ((G (q)*G (2*mp+1-q))/(G (q+1)*G (mp+1-q)))=
  (1-1/G (q+1)^2)*
  (1-(mp:Q)/(G (mp+1-q)*G (2*mp-q))):=by
  have e1:G (mp-q)=G (mp+1-q)-1:=by
   (try dsimp[G]);exact_mod_cast (show ((mp-q:ℕ):ℤ)=((mp+1-q:ℕ):ℤ)-1 by omega)
  have e2:G (2*mp+1-q)=G (2*mp-q)+1:=by
   (try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=((2*mp-q:ℕ):ℤ)+1 by omega)
  have e3:G (2*mp-q)-G (mp+1-q)+1=(mp:Q):=by
   (try dsimp[G]);exact_mod_cast (show ((2*mp-q:ℕ):ℤ)-((mp+1-q:ℕ):ℤ)+1=(mp:ℤ) by omega)
  rw[e1,e2,<- e3];push_cast;field_simp[j.ne',h.ne',g.ne'];ring
 have u :
  1-1/G (q+1)^2-(mp:Q)/(G (mp+1-q)*G (2*mp-q))<=
  (1-1/G (q+1)^2)*
  (1-(mp:Q)/(G (mp+1-q)*G (2*mp-q))):=by
  have h2:0<=(1/G (q+1)^2)*((mp:Q)/(G (mp+1-q)*G (2*mp-q))):=by
   positivity
  linarith
 have h3:1/G (q+1)^2<=9/G (D+2)^2:=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have f:(D+2)^2<=9*(q+1)^2:=(by nlinarith);have r:G ((D+2)^2)<=G (9*(q+1)^2):=(by exact_mod_cast f);push_cast at r ⊢;linarith
 have h4:(mp:Q)/(G (mp+1-q)*G (2*mp-q))<=16/(5*G (mp+4)):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have h5:mp+4<=4*(mp+1-q):=(by omega);have h6:5*mp<=4*(2*mp-q):=(by omega);have f:5*mp*(mp+4)<=16*((mp+1-q)*(2*mp-q)):=(by nlinarith);have r:G (5*mp*(mp+4))<=G (16*((mp+1-q)*(2*mp-q))):=by
   (try dsimp[G]);exact_mod_cast f
  push_cast at r ⊢;linarith
 have h7:96/(3*(mp:Q)+8)^2<=6/G (D+2)^2:=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have f:16*(D+2)^2<=(3*mp+8)^2:=(by nlinarith);have r:G (16*(D+2)^2)<=G ((3*mp+8)^2):=(by exact_mod_cast f);push_cast at r ⊢;linarith
 have h8:10/(3*(mp:Q)+14)<=5/G (m+mp+7):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have f:2*(m+mp+7)<=3*mp+14:=(by omega);have r:G (2*(m+mp+7))<=G (3*mp+14):=(by exact_mod_cast f);push_cast at r ⊢;linarith
 have v:16/(5*G (mp+4))<=96/(3*(mp:Q)+8)^2+10/(3*(mp:Q)+14):=by
  have h9:(0:Q)<(3*(mp:Q)+8)^2:=(by positivity);have ha:(0:Q)<3*(mp:Q)+14:=(by positivity);have hb:(0:Q)<5*G (mp+4):=(by positivity);have s:=Aa ((mp-6:ℕ):ℤ) (by omega);have l:=R s;have hc:(mp:Q)=G (mp-6)+6:=by
   (try dsimp[G]);exact_mod_cast (show (mp:ℤ)=((mp-6:ℕ):ℤ)+6 by omega)
  have x:0<=96*(3*(mp:Q)+14)*(5*G (mp+4))+10*(3*(mp:Q)+8)^2*(5*G (mp+4)) -
   16*(3*(mp:Q)+8)^2*(3*(mp:Q)+14):=by
   push_cast;rw[hc];exact O l (by push_cast;ring)
  have y:96/(3*(mp:Q)+8)^2+10/(3*(mp:Q)+14) -
   16/(5*G (mp+4))=
   (96*(3*(mp:Q)+14)*(5*G (mp+4))+10*(3*(mp:Q)+8)^2*(5*G (mp+4)) -
    16*(3*(mp:Q)+8)^2*(3*(mp:Q)+14)) /
   ((3*(mp:Q)+8)^2*(3*(mp:Q)+14)*(5*G (mp+4))):=by
   field_simp[h9.ne',ha.ne',hb.ne']
  have h2:0<=96/(3*(mp:Q)+8)^2+10/(3*(mp:Q)+14) -
   16/(5*G (mp+4)):=by
   rw[y];exact div_nonneg x (by positivity)
  linarith
 have t:15/G (D+2)^2=9/G (D+2)^2+6/G (D+2)^2:=(by ring);rw[i];linarith
lemma Hi (u w:ℕ->ℤ)(m mp D:ℕ) (f:4<=D) (e:m<=mp) (g:2*D<=m+mp) (h:3*m<=2*D) (c:∀ p,0<=u p) (a:∀ p,m< p->u p=0) (d:∀ q,0<=w q) (b:∀ q< mp,((q+1:ℕ):ℤ)*((2*mp-q:ℕ):ℤ)*w (q+1)= ((q+2:ℕ):ℤ)*((mp-q:ℕ):ℤ)*w q) : (((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) - 5*((D+2:ℕ):ℤ)^2)*(∑ p∈range (D+1),u p*w (D-p))^2<= ((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)* (∑ p∈range D,u p*w (D-1 - p))* (∑ p∈range (D+2),u p*w (D+1-p)):=by
 have s:D< mp:=(by omega);have v:m< D:=(by omega);set T:Q:=1-15/G (D+2)^2-5/G (m+mp+7)
 suffices hQ:T*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)) by
  have x:(0:Q)<G (D+2)^2:=(by positivity);have hn:(0:Q)<G (m+mp+7):=(by positivity);have l:=mul_le_mul_of_nonneg_left hQ (mul_pos x hn).le;have y:G (D+2)^2*G (m+mp+7)*T=G (D+2)^2*G (m+mp+7)-15*G (m+mp+7) -
   5*G (D+2)^2:=by
   dsimp only[T];field_simp[x.ne',hn.ne']
  have hZ:((((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) -
   5*((D+2:ℕ):ℤ)^2:ℤ):Q)*
   ((∑ p∈range (D+1),u p*w (D-p):ℤ):Q)^2<=
   ((((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ):ℤ):Q)*((∑ p∈range D,u p*w (D-1 - p):ℤ):Q)*((∑ p∈range (D+2),u p*w (D+1-p):ℤ):Q):=by
   rw[<- mul_assoc,y]at l;push_cast at l ⊢;linarith
  exact_mod_cast hZ
 have r:0<=T:=by
  dsimp only[T];have h1:15/G (D+2)^2<=15/36:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   have:(6:Q)<=G (D+2):=by exact_mod_cast (show 6<=D+2 by omega)
   nlinarith
  have h2:5/G (m+mp+7)<=5/15:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   have:(15:Q)<=G (m+mp+7):=by exact_mod_cast (show 15<=m+mp+7 by omega)
   nlinarith
  linarith
 let t:ℕ->Q:=fun p=>(u p:Q)*(w (D-p):Q);let α:ℕ->Q:=fun p=> if p<=m then (G (D-p+2)*G (mp-(D-p))) /
  (G (D-p+1)*G (2*mp-(D-p))) else 0
 let β:ℕ->Q:=fun p=> if p<=m then (G (D-p)*G (2*mp+1-(D-p))) /
  (G (D-p+1)*G (mp+1-(D-p))) else 0
 have z:=Gm (range (D+1)) t α β T r
  (fun p _=> mul_nonneg (by exact_mod_cast c _) (by exact_mod_cast d _))
  (fun p _=> by dsimp only[α];split_ifs<;> positivity)
  (fun p _=> by dsimp only[β];split_ifs<;> positivity)
  (fun p hp hpos=> by
   rw[mem_range]at hp;have i:p<=m:=by
    by_contra hc;push Not at hc
    have:t p=0:=by simp[t,a p hc]
    linarith
   dsimp only[α,β];rw[if_pos i,if_pos i]
   exact Hh m mp D p f e g h i)
 have h0:∑ p∈range (D+1),α p*t p<=∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q):=by
  rw[sum_range_succ (n:=D+1)];have j:0<=(u (D+1):Q)*(w (D+1-(D+1)):Q):=mul_nonneg (by exact_mod_cast c _) (by exact_mod_cast d _)
  suffices heq:∑ p∈range (D+1),α p*t p=∑ p∈range (D+1),(u p:Q)*(w (D+1-p):Q) by linarith
  refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[α,t]
  by_cases i:p<=m
  . rw[if_pos i];have hw:=Gt b (p:=D-p) (by omega);rw[show D+1-p=D-p+1 by omega,hw];ring
  . rw[if_neg i,zero_mul,a p (by omega),Int.cast_zero,zero_mul]
 have h3:∑ p∈range (D+1),β p*t p=∑ p∈range D,(u p:Q)*(w (D-1 - p):Q):=by
  rw[sum_range_succ];have j:β D*t D=0:=(by simp[β,show ¬ D<=m by omega]);rw[j,add_zero];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;dsimp only[β,t]
  by_cases i:p<=m
  . rw[if_pos i];have hw:=Ib b (p:=D-p) (by omega) (by omega);rw[show D-1 - p=D-p - 1 by omega,hw];ring
  . rw[if_neg i,zero_mul,a p (by omega),Int.cast_zero,zero_mul]
 have k:0<=∑ p∈range D,(u p:Q)*(w (D-1 - p):Q):=sum_nonneg fun p _=> mul_nonneg (by exact_mod_cast c _) (by exact_mod_cast d _)
 calc T*(∑ p∈range (D+1),t p)^2
       <=(∑ p∈range (D+1),α p*t p)*(∑ p∈range (D+1),β p*t p):=z
  _<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)):=by
   rw[h3];exact mul_le_mul_of_nonneg_right h0 k
lemma Or (p q s t:Q) (a:s+1 ≠ 0) (b:t+1 ≠ 0) (c:p+2*s ≠ 0) (d:q+2*t ≠ 0) : ((p+2)*s/(p+2*s)+(q+2)*t/(q+2*t))* (p*(p+2*s+1)/(s+1)+q*(q+2*t+1)/(t+1))= (p+q)*(p+q+4) - (p+q+4)*(p*(p+s)/((s+1)*(p+2*s))+q*(q+t)/((t+1)*(q+2*t)))+ (p*t-q*s)*((q+2)*p*(p+2*s+1)/(s+1)-(p+2)*q*(q+2*t+1)/(t+1)) / ((p+2*s)*(q+2*t)):=by
 field_simp[a,b,c,d];ring
lemma Ru (p q s:ℕ) (c:1<=q) (d:2<=s) (a:3*s+1<=2*p) (b:4*q<=2*p+6*s-2) : 0<=((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) - ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)/((q:Q)+1):=by
 set f:ℕ:=s-2;set x:ℕ:=2*p-3*s-1;set u:ℕ:=4*(q-1);set L:ℕ:=9*f+x+13;set v:ℕ:=L-u;have t:u+v=L:=(by omega);have r:(0:Q)<(L:Q):=(by exact_mod_cast (show 0< L by omega));have e:(0:Q)<(s:Q)+1:=(by positivity);rw[sub_nonneg,div_le_div_iff₀ (by positivity) e];have h:=Sy (f:ℤ) (x:ℤ) (u:ℤ) (v:ℤ)
  (by omega) (by omega) (by omega) (by omega)
 have g:=R h;have i:(L:Q)=9*(f:Q)+(x:Q)+13:=(by exact_mod_cast (show (L:ℤ)=9*(f:ℤ)+(x:ℤ)+13 by omega));have w:(u:Q)+(v:Q)=(L:Q):=(by exact_mod_cast t);have z:(s:Q)=(f:Q)+2:=(by exact_mod_cast (show (s:ℤ)=(f:ℤ)+2 by omega));have j:(p:Q)=(3*(f:Q)+(x:Q)+7)/2:=by
  have:2*(p:Q)=3*(f:Q)+(x:Q)+7:=by exact_mod_cast (show 2*(p:ℤ)=3*(f:ℤ)+(x:ℤ)+7 by omega)
  linarith
 have k:(q:Q)=((u:Q)+4)/4:=by
  have:4*(q:Q)=(u:Q)+4:=by exact_mod_cast (show 4*(q:ℤ)=(u:ℤ)+4 by omega)
  linarith
 have l:(v:Q)=9*(f:Q)+(x:Q)+13-(u:Q):=by linarith
 have m:0<=64*(L:Q)^2*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)*((q:Q)+1) -
  ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)*((s:Q)+1)):=by
  rw[j,k,z,i];exact O g (by push_cast;rw[l];ring)
 have n:(0:Q)<64*(L:Q)^2:=(by positivity);have y:=nonneg_of_mul_nonneg_right m n;linarith
lemma Rv (D p q s a:ℕ) (e:p+q=D) (f:1<=q) (g:2<=s) (b:3*s+1<=2*p) (c:4*q<=2*p+6*s-2) (d:a=D-s) :
 let B_tight:Q:=((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
  ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)/((q:Q)+1)
 0<=11+5*((D:Q)+2)/4 -
  ((D:Q)+4)*((p:Q)*((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))+(q:Q)*((q:Q)+(a:Q))/(((a:Q)+1)*((q:Q)+2*(a:Q))))+
  ((p:Q)*(a:Q)-(q:Q)*(s:Q))*B_tight /
   (((p:Q)+2*(s:Q))*((q:Q)+2*(a:Q))):=by
 intro B_tight;set m:ℕ:=s-2;set x:ℕ:=2*p-3*s-1;set u:ℕ:=4*(q-1);set L:ℕ:=9*m+x+13;set v:ℕ:=L-u;have h0:u+v=L:=(by omega);have z:(0:Q)<(L:Q):=(by exact_mod_cast (show 0< L by omega));have k:(0:Q)<(s:Q)+1:=(by positivity);have l:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have i:(0:Q)<(a:Q)+1:=(by positivity);have h:(0:Q)<(q:Q)+2*(a:Q):=by
  have:0< q+2*a:=by omega
  exact_mod_cast this
 have j:(0:Q)<16384*(L:Q)^4*(((s:Q)+1)*((q:Q)+1)*((p:Q)+2*(s:Q))*((a:Q)+1)*((q:Q)+2*(a:Q))):=by
  positivity
 have t:=Sz (m:ℤ) (x:ℤ) (u:ℤ) (v:ℤ)
  (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast h0)
 have n:=R t
 have r:0<=16384*(L:Q)^4*(((s:Q)+1)*((q:Q)+1)*((p:Q)+2*(s:Q))*((a:Q)+1)*((q:Q)+2*(a:Q)))*(11+5*((D:Q)+2)/4 -
  ((D:Q)+4)*((p:Q)*((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))+(q:Q)*((q:Q)+(a:Q))/(((a:Q)+1)*((q:Q)+2*(a:Q))))+
  ((p:Q)*(a:Q)-(q:Q)*(s:Q))*B_tight /
   (((p:Q)+2*(s:Q))*((q:Q)+2*(a:Q)))):=by
  have es:(s:Q)=(m:Q)+2:=(by exact_mod_cast (show (s:ℤ)=(m:ℤ)+2 by omega));have ep:(p:Q)=(3*(m:Q)+(x:Q)+7)/2:=by
   have:2*(p:Q)=3*(m:Q)+(x:Q)+7:=by exact_mod_cast (show 2*(p:ℤ)=3*(m:ℤ)+(x:ℤ)+7 by omega)
   linarith
  have h1:(q:Q)=((u:Q)+4)/4:=by
   have:4*(q:Q)=(u:Q)+4:=by exact_mod_cast (show 4*(q:ℤ)=(u:ℤ)+4 by omega)
   linarith
  have eL:(L:Q)=9*(m:Q)+(x:Q)+13:=(by exact_mod_cast (show (L:ℤ)=9*(m:ℤ)+(x:ℤ)+13 by omega));have eD:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast e.symm);have h2:(a:Q)=(p:Q)+(q:Q)-(s:Q):=by
   exact_mod_cast (show (a:ℤ)=(p:ℤ)+(q:ℤ)-(s:ℤ) by omega)
  dsimp only[B_tight]
  have y:16384*(L:Q)^4*(((s:Q)+1)*((q:Q)+1)*((p:Q)+2*(s:Q))*((a:Q)+1)*((q:Q)+2*(a:Q)))*(11+5*((D:Q)+2)/4 -
   ((D:Q)+4)*((p:Q)*((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))+(q:Q)*((q:Q)+(a:Q))/(((a:Q)+1)*((q:Q)+2*(a:Q))))+
   ((p:Q)*(a:Q)-(q:Q)*(s:Q))*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
    ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)/((q:Q)+1)) /
    (((p:Q)+2*(s:Q))*((q:Q)+2*(a:Q))))=
   16384*(L:Q)^4*(
    (11+5*((D:Q)+2)/4)*(((s:Q)+1)*((q:Q)+1)*((p:Q)+2*(s:Q))*((a:Q)+1)*((q:Q)+2*(a:Q))) -
    ((D:Q)+4)*(p:Q)*((p:Q)+(s:Q))*((q:Q)+1)*((a:Q)+1)*((q:Q)+2*(a:Q)) -
    ((D:Q)+4)*(q:Q)*((q:Q)+(a:Q))*((s:Q)+1)*((q:Q)+1)*((p:Q)+2*(s:Q))+
    ((p:Q)*(a:Q)-(q:Q)*(s:Q))*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)*((q:Q)+1) -
     ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)*((s:Q)+1))*((a:Q)+1)):=by
   have w:(0:Q)<(q:Q)+1:=(by positivity);field_simp[k.ne',w.ne',l.ne',i.ne',h.ne'];ring
  rw[y,eD,h2,es,ep,h1,eL];exact O n (by push_cast;ring)
 exact nonneg_of_mul_nonneg_right r j
lemma Xk (m mp D p q:ℕ) (f:4<=D) (g:2*D<3*m) (d:2*D<3*mp) (i:m<2*D) (e:mp<2*D) (j:2*D<=m+mp) (b:p+q=D) (k:1<=p) (a:1<=q) (c:2<=m-p) (l:2<=mp-q) (_hwlog:q*m<=p*mp) (n:3*m<5*p) : G (D+1)*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (p+2)*G (m-p)/G (2*m-p)+ G (q+2)*G (mp-q)/G (2*mp-q))* ((p:Q)*G (2*m+1-p)/G (m+1-p)+ (q:Q)*G (2*mp+1-q)/G (mp+1-q)):=by
 set s:ℕ:=m-p;set t:ℕ:=mp-q;have g5:m=p+s:=(by omega);have g2:mp=q+t:=(by omega);have g3:2*q<=mp:=(by nlinarith);have ht:q<=t:=(by omega);have hb:3*s+1<=2*p:=(by omega);have hc:4*q<=2*p+6*s-2:=(by omega);set s0:ℕ:=s-2;set x:ℕ:=2*p-3*s-1;set u:ℕ:=4*(q-1);set L:ℕ:=9*s0+x+13;set v:ℕ:=L-u;have gb:u+v=L:=(by omega);have g4:(0:Q)<(L:Q):=(by exact_mod_cast (show 0< L by omega));set hq:ℕ:=2*D-m;have hu:hq<=mp:=(by omega);have hv:hq=2*q+p-s:=(by omega);have hw:s< p:=(by omega);have hf:(0:Q)<(s:Q)+1:=(by positivity);have h4:(0:Q)<(t:Q)+1:=(by positivity);have y:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have z:(0:Q)<(q:Q)+2*(t:Q):=(by positivity);have g6:=Or (p:Q) (q:Q) (s:Q) (t:Q)
  hf.ne' h4.ne' y.ne' z.ne'
 have hg :
  (G (p+2)*G (m-p)/G (2*m-p)+G (q+2)*G (mp-q)/G (2*mp-q))*
  ((p:Q)*G (2*m+1-p)/G (m+1-p)+(q:Q)*G (2*mp+1-q)/G (mp+1-q))=
  (((p:Q)+2)*(s:Q)/((p:Q)+2*(s:Q))+((q:Q)+2)*(t:Q)/((q:Q)+2*(t:Q)))*
  ((p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1)+(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)):=by
  have e1:G (2*m-p)=(p:Q)+2*(s:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*m-p:ℕ):ℤ)=(p:ℤ)+2*(s:ℤ) by omega)
  have e2:G (2*mp-q)=(q:Q)+2*(t:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*mp-q:ℕ):ℤ)=(q:ℤ)+2*(t:ℤ) by omega)
  have e3:G (2*m+1-p)=(p:Q)+2*(s:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((2*m+1-p:ℕ):ℤ)=(p:ℤ)+2*(s:ℤ)+1 by omega)
  have e4:G (2*mp+1-q)=(q:Q)+2*(t:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=(q:ℤ)+2*(t:ℤ)+1 by omega)
  have e5:G (m+1-p)=(s:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((m+1-p:ℕ):ℤ)=(s:ℤ)+1 by omega)
  have e6:G (mp+1-q)=(t:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-q:ℕ):ℤ)=(t:ℤ)+1 by omega)
  rw[e1,e2,e3,e4,e5,e6];push_cast;rfl
 rw[hg,g6];have hh:(p:Q)+(q:Q)=(D:Q):=by (try dsimp[G]);exact_mod_cast b
 have h5:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=(D:Q)*((D:Q)+4)-11-5*((D:Q)+2)/4:=by
  have hi:(0:Q)<G (D+2)^2:=(by positivity);have hl:(0:Q)<G (m+mp+7):=(by positivity);have g7:11<=15*G (D+1)*G (D+3)/G (D+2)^2-3:=by
   rw[le_sub_iff_add_le,le_div_iff₀ hi];have hx:(4:Q)<=(D:Q):=(by exact_mod_cast f);push_cast;nlinarith only[hx]
  have g8:5*((D:Q)+2)/4<=5*G (D+1)*G (D+3)/G (m+mp+7):=by
   rw[div_le_div_iff₀ (by norm_num) hl];have hj:G (m+mp+7)<=4*(D:Q)+5:=by
    exact_mod_cast (show m+mp+7<=4*D+5 by omega)
   have g9:(0:Q)<=(D:Q):=(by positivity);push_cast at hj ⊢;nlinarith only[hj,g9]
  have hy:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))=(D:Q)*((D:Q)+4)+3 -
   15*G (D+1)*G (D+3)/G (D+2)^2 -
   5*G (D+1)*G (D+3)/G (m+mp+7):=by
   push_cast;ring
  linarith only[g7,g8,hy]
 set r:ℕ:=hq-q;have hm:r=D-s:=(by omega);have hd:r<=t:=(by omega);have h0:(0:Q)<(q:Q)+2*(r:Q):=by
  have:0< q+2*r:=by omega
  exact_mod_cast this
 have hs:(0:Q)<(r:Q)+1:=(by positivity);have h8:((q:Q)+(t:Q))/(((t:Q)+1)*((q:Q)+2*(t:Q)))<=((q:Q)+(r:Q))/(((r:Q)+1)*((q:Q)+2*(r:Q))):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hz:(r:Q)<=(t:Q):=(by exact_mod_cast hd);have hp:(1:Q)<=(q:Q):=(by exact_mod_cast a);have hr:((q:Q)+(r:Q))*(((t:Q)+1)*((q:Q)+2*(t:Q))) -
   ((q:Q)+(t:Q))*(((r:Q)+1)*((q:Q)+2*(r:Q)))=
   ((t:Q)-(r:Q))*(2*(t:Q)*(r:Q)+2*(q:Q)*((t:Q)+(r:Q))+(q:Q)^2+(q:Q)):=by ring
  have ga:0<=((t:Q)-(r:Q))*(2*(t:Q)*(r:Q)+2*(q:Q)*((t:Q)+(r:Q))+(q:Q)^2+(q:Q)):=mul_nonneg (by linarith) (by positivity);linarith
 set w:Q:=((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
  ((p:Q)+2)*(q:Q)*(3*(q:Q)+1)/((q:Q)+1)
 have he:w<=((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
  ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1):=by
  dsimp only[w]
  suffices h:((q:Q)+2*(t:Q)+1)/((t:Q)+1)<=(3*(q:Q)+1)/((q:Q)+1) by
   have g0:0<=((p:Q)+2)*(q:Q):=by positivity
   have:=mul_le_mul_of_nonneg_left h g0
   linarith [show ((p:Q)+2)*(q:Q)*(((q:Q)+2*(t:Q)+1)/((t:Q)+1))=((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1) by ring,show ((p:Q)+2)*(q:Q)*((3*(q:Q)+1)/((q:Q)+1))=((p:Q)+2)*(q:Q)*(3*(q:Q)+1)/((q:Q)+1) by ring]
  rw[div_le_div_iff₀ h4 (by positivity)];have g1:(q:Q)<=(t:Q):=(by exact_mod_cast ht);have hp:(1:Q)<=(q:Q):=(by exact_mod_cast a);nlinarith only[g1,hp]
 have hn:0<=w:=Ru p q s a c hb hc;have h3:((p:Q)*(r:Q)-(q:Q)*(s:Q))/((q:Q)+2*(r:Q))<=((p:Q)*(t:Q)-(q:Q)*(s:Q))/((q:Q)+2*(t:Q)):=by
  rw[div_le_div_iff₀ h0 z];have hz:(r:Q)<=(t:Q):=(by exact_mod_cast hd);have hr:((p:Q)*(t:Q)-(q:Q)*(s:Q))*((q:Q)+2*(r:Q)) -
   ((p:Q)*(r:Q)-(q:Q)*(s:Q))*((q:Q)+2*(t:Q))=
   (q:Q)*((t:Q)-(r:Q))*((p:Q)+2*(s:Q)):=by ring
  have ga:0<=(q:Q)*((t:Q)-(r:Q))*((p:Q)+2*(s:Q)):=mul_nonneg (mul_nonneg (by positivity) (by linarith)) y.le;linarith
 have h6:0<=(p:Q)*(r:Q)-(q:Q)*(s:Q):=by
  have:(p:Q)*(r:Q)-(q:Q)*(s:Q)=(D:Q)*((p:Q)-(s:Q)):=by
   have:(r:Q)=(p:Q)+(q:Q)-(s:Q):=by exact_mod_cast (show (r:ℤ)=(p:ℤ)+(q:ℤ)-(s:ℤ) by omega)
   rw[this,<- hh];ring
  rw[this];exact mul_nonneg (by positivity) (by exact_mod_cast (show (0:ℤ)<=(p:ℤ)-(s:ℤ) by omega))
 have h9:0<=(p:Q)*(t:Q)-(q:Q)*(s:Q):=by
  have:(0:Q)<=((p:Q)*(r:Q)-(q:Q)*(s:Q))/((q:Q)+2*(r:Q)):=div_nonneg h6 h0.le
  have:=le_trans this h3
  rw[le_div_iff₀ z]at this;linarith
 have ha:((p:Q)*(r:Q)-(q:Q)*(s:Q))*w /
  (((p:Q)+2*(s:Q))*((q:Q)+2*(r:Q)))<=
  ((p:Q)*(t:Q)-(q:Q)*(s:Q))*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
   ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)) /
   (((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q))):=by
  have h1:(((p:Q)*(r:Q)-(q:Q)*(s:Q))/((q:Q)+2*(r:Q)))*w<=(((p:Q)*(t:Q)-(q:Q)*(s:Q))/((q:Q)+2*(t:Q)))*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
   ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)):=
   mul_le_mul h3 he hn (div_nonneg h9 z.le)
  have h2:=div_le_div_of_nonneg_right h1 y.le;have eL:(((p:Q)*(r:Q)-(q:Q)*(s:Q))/((q:Q)+2*(r:Q)))*w /
   ((p:Q)+2*(s:Q))=
   ((p:Q)*(r:Q)-(q:Q)*(s:Q))*w /
    (((p:Q)+2*(s:Q))*((q:Q)+2*(r:Q))):=by
   field_simp[h0.ne',y.ne']
  have eR:(((p:Q)*(t:Q)-(q:Q)*(s:Q))/((q:Q)+2*(t:Q)))*(((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
   ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)) /
   ((p:Q)+2*(s:Q))=
   ((p:Q)*(t:Q)-(q:Q)*(s:Q))*
   (((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
    ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)) /
   (((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q))):=by
   field_simp[z.ne',y.ne']
  linarith
 have hk:=Rv D p q s r b a c hb hc hm;dsimp only at hk;have h7:(q:Q)*((q:Q)+(t:Q))/(((t:Q)+1)*((q:Q)+2*(t:Q)))<=(q:Q)*((q:Q)+(r:Q))/(((r:Q)+1)*((q:Q)+2*(r:Q))):=by
  have:=mul_le_mul_of_nonneg_left h8 (by positivity:(0:Q)<=(q:Q))
  linarith [show (q:Q)*(((q:Q)+(t:Q))/(((t:Q)+1)*((q:Q)+2*(t:Q))))=(q:Q)*((q:Q)+(t:Q))/(((t:Q)+1)*((q:Q)+2*(t:Q))) by ring,show (q:Q)*(((q:Q)+(r:Q))/(((r:Q)+1)*((q:Q)+2*(r:Q))))=(q:Q)*((q:Q)+(r:Q))/(((r:Q)+1)*((q:Q)+2*(r:Q))) by ring]
 have ho:(0:Q)<=(D:Q)+4:=(by positivity);rw[hh];nlinarith only[h5,ha,hk,h7,ho]
lemma U6 (p q:ℕ)(d:2<=p)(f:p< q)(e:q<=3*p-1) : (28*((q:Q)-(p:Q))+9*((p:Q)+2))^2<=2304*((q:Q)+2)*((p:Q)-1):=by
 have m:(2:Q)<=(p:Q):=(by exact_mod_cast d);have n:(0:Q)<=(p:Q)-2:=(by linarith);have h:(p:Q)+1<=(q:Q):=(by exact_mod_cast (show p+1<=q by omega));have i:(q:Q)<=3*(p:Q)-1:=(by exact_mod_cast (show (q:ℤ)<=3*(p:ℤ)-1 by omega));have j:=Ii (a:=-784)
  (b:=2304*((p:Q)-1)+56*(19*(p:Q)-18))
  (c:=4608*((p:Q)-1)-(19*(p:Q)-18)^2)
  (x:=(q:Q)) (lo:=(p:Q)+1) (hi:=3*(p:Q)-1)
  (by norm_num) h i
  (by
   have k:-784*((p:Q)+1)^2+(2304*((p:Q)-1)+56*(19*(p:Q)-18))*((p:Q)+1)+(4608*((p:Q)-1)-(19*(p:Q)-18)^2)=2223*((p:Q)-2)^2+12672*((p:Q)-2)+7424:=by ring
   rw[k];positivity)
  (by
   have l:-784*(3*(p:Q)-1)^2+(2304*((p:Q)-1)+56*(19*(p:Q)-18))*(3*(p:Q)-1)+(4608*((p:Q)-1)-(19*(p:Q)-18)^2)=2687*((p:Q)-2)^2+7440*((p:Q)-2)+1728:=by ring
   rw[l];positivity)
 have g:2304*((q:Q)+2)*((p:Q)-1)-(28*((q:Q)-(p:Q))+9*((p:Q)+2))^2=-784*(q:Q)^2+(2304*((p:Q)-1)+56*(19*(p:Q)-18))*(q:Q)+(4608*((p:Q)-1)-(19*(p:Q)-18)^2):=(by ring);linarith only[j,g]
lemma Sg (m mp D p q:ℕ) (e:4<=D) (c:2*D<3*m) (b:mp<2*D) (f:2*D<=m+mp) (g:p+q=D) (h:1<=q) (i:2<=m-p) (j:2<=mp-q) (d:q*m<=p*mp) (k:5*p<=3*m) : -9<=((p:Q)*G (mp-q)-(q:Q)*G (m-p))* (((q:Q)+2)*(p:Q)*((p:Q)+2*G (m-p)+1)/(G (m-p)+1) - ((p:Q)+2)*(q:Q)*((q:Q)+2*G (mp-q)+1)/(G (mp-q)+1)) / (((p:Q)+2*G (m-p))*((q:Q)+2*G (mp-q))):=by
 set s:ℕ:=m-p;set t:ℕ:=mp-q;have hw:m=p+s:=(by omega);have ht:mp=q+t:=(by omega);have hu:2*q<=mp:=(by nlinarith);have g3:q<=t:=(by omega);have ho:q<3*p:=(by nlinarith);have h5:2<=p:=(by omega);have hv:2*p<=3*s:=(by omega);have n:(0:Q)<=(p:Q)*(t:Q)-(q:Q)*(s:Q):=by
  have:q*s<=p*t:=by nlinarith
  have:(q:Q)*(s:Q)<=(p:Q)*(t:Q):=by exact_mod_cast this
  linarith
 set l:Q:=(p:Q)*(t:Q)-(q:Q)*(s:Q);set a:Q:=((q:Q)+2)*((p:Q)-1);set K:Q:=4*((q:Q)-(p:Q))*((s:Q)+1)*((t:Q)+1)+3*(q:Q)*(s:Q)*((q:Q)-(p:Q))+((p:Q)+2)*(q:Q)*((q:Q)-1)-((q:Q)+2)*(p:Q)*((p:Q)-1);have u:(0:Q)<(s:Q)+1:=(by positivity);have r:(0:Q)<(t:Q)+1:=(by positivity);have h8:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have ha:(0:Q)<(q:Q)+2*(t:Q):=(by positivity);have hh :
  ((q:Q)+2)*(p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1) -
   ((p:Q)+2)*(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)=
  (a*l-K)/(((s:Q)+1)*((t:Q)+1)):=by
  dsimp only[l,a,K];field_simp[u.ne',r.ne'];ring
 rw[hh]
 by_cases hqp:q<=p
 . have hb:(q:Q)<=(p:Q):=(by exact_mod_cast hqp);have v:K<=0:=by
    have hp:K=((q:Q)-(p:Q))*(4*((s:Q)+1)*((t:Q)+1)+3*(q:Q)*(s:Q)+((p:Q)*(q:Q)+2*(p:Q)+2*(q:Q)-2)):=by
     dsimp only[K];ring
    rw[hp];have hq:0<=4*((s:Q)+1)*((t:Q)+1)+3*(q:Q)*(s:Q)+((p:Q)*(q:Q)+2*(p:Q)+2*(q:Q)-2):=by
     have y:(2:Q)<=(p:Q):=(by exact_mod_cast h5);have h1:(0:Q)<=4*((s:Q)+1)*((t:Q)+1)+3*(q:Q)*(s:Q)+(p:Q)*(q:Q)+2*(q:Q):=(by positivity);linarith only[y,h1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only[hb]) hq
   have hi:0<=a:=by
    dsimp only[a];have y:(2:Q)<=(p:Q):=(by exact_mod_cast h5);exact mul_nonneg (by positivity) (by linarith only[y])
   have x:0<=l*((a*l-K)/(((s:Q)+1)*((t:Q)+1))):=mul_nonneg n (div_nonneg (by have:=mul_nonneg hi n;linarith only[this,v]) (by positivity));have w:0<=l*((a*l-K)/(((s:Q)+1)*((t:Q)+1))) /
    (((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q))):=
    div_nonneg x (by positivity)
   linarith only[w]
 . push Not at hqp;have hx:3<=q:=(by omega);have h0:0< a:=by
    dsimp only[a];have y:(2:Q)<=(p:Q):=(by exact_mod_cast h5);exact mul_pos (by positivity) (by linarith only[y])
   have hc:4*(((s:Q)+1)*((t:Q)+1))<=((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q)):=by
    have h1:2*((s:Q)+1)<=(p:Q)+2*(s:Q):=by
     have:(2:Q)<=(p:Q):=by exact_mod_cast h5
     linarith
    have h2:2*((t:Q)+1)<=(q:Q)+2*(t:Q):=by
     have:(3:Q)<=(q:Q):=by exact_mod_cast hx
     linarith
    nlinarith only[h1,h2,u,r]
   have z:K<=(7*((q:Q)-(p:Q))+9/4*((p:Q)+2))*(((s:Q)+1)*((t:Q)+1)):=by
    have hg:(q:Q)<=(t:Q)+1:=(by exact_mod_cast (show q<=t+1 by omega));have hy:4*((q:Q)-1)<=9*((s:Q)+1):=by
     exact_mod_cast (show 4*(q-1)<=9*(s+1) by omega)
    have h1:3*(q:Q)*(s:Q)*((q:Q)-(p:Q))<=3*((q:Q)-(p:Q))*(((s:Q)+1)*((t:Q)+1)):=by
     have hb:(0:Q)<=(q:Q)-(p:Q):=(by exact_mod_cast (show (0:ℤ)<=(q:ℤ)-(p:ℤ) by omega));have hz:(q:Q)*(s:Q)<=((s:Q)+1)*((t:Q)+1):=by
      have hj:(0:Q)<=(s:Q):=(by positivity);nlinarith only[hg,hj,r]
     nlinarith only[hb,hz]
    have h2:((p:Q)+2)*(q:Q)*((q:Q)-1)<=(9/4*((p:Q)+2))*(((s:Q)+1)*((t:Q)+1)):=by
     have hd:(0:Q)<=(q:Q)-1:=(by exact_mod_cast (show (0:ℤ)<=(q:ℤ)-1 by omega));have hk:(0:Q)<=(q:Q):=(by positivity);have hr:4*((q:Q)*((q:Q)-1))<=9*(((s:Q)+1)*((t:Q)+1)):=by
      nlinarith only[hg,hy,hd,hk,u,r]
     have he:(0:Q)<=(p:Q)+2:=(by positivity);nlinarith only[hr,he]
    have h3:0<=((q:Q)+2)*(p:Q)*((p:Q)-1):=by
     have hp2':(2:Q)<=(p:Q):=(by exact_mod_cast h5);exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
    dsimp only[K];linarith only[h1,h2,h3]
   have h6:(28*((q:Q)-(p:Q))+9*((p:Q)+2))^2<=2304*((q:Q)+2)*((p:Q)-1):=U6 p q h5 (by omega) (by omega)
   by_cases v:K<=0
   . have x:0<=l*((a*l-K)/(((s:Q)+1)*((t:Q)+1))):=mul_nonneg n (div_nonneg (by nlinarith only[h0,n,v]) (by positivity));have w:0<=l*((a*l-K)/(((s:Q)+1)*((t:Q)+1))) /
      (((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q))):=
      div_nonneg x (by positivity)
     linarith only[w]
   . push Not at v;have hl:K^2<=144*a*(((s:Q)+1)*((t:Q)+1))^2:=by
      have hm:0<=(7*((q:Q)-(p:Q))+9/4*((p:Q)+2))*(((s:Q)+1)*((t:Q)+1)):=by
       linarith only[v,z]
      have h1:K^2<=((7*((q:Q)-(p:Q))+9/4*((p:Q)+2))*(((s:Q)+1)*((t:Q)+1)))^2:=by
       rw[sq,sq];exact mul_le_mul z z v.le hm
      have h2:(7*((q:Q)-(p:Q))+9/4*((p:Q)+2))^2<=144*a:=by
       dsimp only[a];linarith only[h6,show (28*((q:Q)-(p:Q))+9*((p:Q)+2))^2=16*(7*((q:Q)-(p:Q))+9/4*((p:Q)+2))^2 by ring]
      have h3:0<=(((s:Q)+1)*((t:Q)+1))^2:=(by positivity);have h4:=mul_le_mul_of_nonneg_right h2 h3;rw[mul_pow]at h1;exact le_trans h1 h4
     have hn:-36*(((s:Q)+1)*((t:Q)+1))^2<=l*(a*l-K):=by
      have g0:0<=(2*a*l-K)^2:=sq_nonneg _;have g1:4*a*(l*(a*l-K))=(2*a*l-K)^2-K^2:=(by ring);have hs:4*a*(-36*(((s:Q)+1)*((t:Q)+1))^2)<=4*a*(l*(a*l-K)):=by
       linarith only[hl,g0,g1]
      exact le_of_mul_le_mul_left hs (by linarith only[h0])
     have h7:(0:Q)<(((s:Q)+1)*((t:Q)+1))*(((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q))):=by
      positivity
     have g2:l*((a*l-K)/(((s:Q)+1)*((t:Q)+1))) /
      (((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q)))=
      (l*(a*l-K)) /
      ((((s:Q)+1)*((t:Q)+1))*(((p:Q)+2*(s:Q))*((q:Q)+2*(t:Q)))):=by
      field_simp[u.ne',r.ne',h8.ne',ha.ne']
     rw[g2,le_div_iff₀ h7];have hf:(0:Q)<=((s:Q)+1)*((t:Q)+1):=(by positivity);have h9:=mul_le_mul_of_nonneg_left hc hf;linarith only[hn,h9,show (((s:Q)+1)*((t:Q)+1))*(4*(((s:Q)+1)*((t:Q)+1)))=4*(((s:Q)+1)*((t:Q)+1))^2 by ring]
lemma K6 (m mp D:ℕ) (c:4<=D) (d:2*D<3*m) (a:2*D<3*mp) (e:m<2*D) (b:mp<2*D) (f:2*D<=m+mp) : 0<=84*(3*(m:Q))*(15*((D:Q)+1)*((D:Q)+3)+2*(3*(m:Q)+3*(mp:Q)+21)) - ((D:Q)+4)*(3*(m:Q)+3*(mp:Q)+21)*(56*(3*(m:Q))+75*(6*(D:Q)-3*(mp:Q))):=by
 set h:Q:=(D:Q);set g:Q:=3*(mp:Q);have q:h=G (D-4)+4:=by dsimp only[h];(try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
 have i:∀ x:Q,84*x*(15*(h+1)*(h+3)+2*(x+g+21)) -
  (h+4)*(x+g+21)*(56*x+75*(6*h-g))=
  (168-56*(h+4))*x^2+(84*(15*(h+1)*(h+3)+2*(g+21)) -
   (h+4)*(56*(g+21)+75*(6*h-g)))*x+
   (-(h+4)*(g+21)*(75*(6*h-g))):=fun x=> by ring
 have s:0<=84*(6*h)*(15*(h+1)*(h+3)+2*(6*h+g+21)) -
  (h+4)*(6*h+g+21)*(56*(6*h)+75*(6*h-g)):=by
  have k:=Sb ((D-4:ℕ):ℤ) ((3*mp-2*D:ℕ):ℤ)
   ((6*D-3*mp:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
  have j:=R k;have l:(0:Q)<(4*(G (D-4)+4))^2:=(by positivity);have n:g=2*(G (D-4)+4)+G (3*mp-2*D):=by
   dsimp only[g];(try dsimp[G]);exact_mod_cast (show (3*mp:ℤ)=2*(((D-4:ℕ):ℤ)+4)+((3*mp-2*D:ℕ):ℤ) by omega)
  have p:0<=(4*(G (D-4)+4))^2*(84*(6*h)*(15*(h+1)*(h+3)+2*(6*h+g+21)) -
   (h+4)*(6*h+g+21)*(56*(6*h)+75*(6*h-g))):=by
   rw[q,n];exact O j (by push_cast;ring)
  exact nonneg_of_mul_nonneg_right p l
 rw[i];have w:(4:Q)<=h:=by dsimp only[h];exact_mod_cast c
 have t:3*(m:Q)<=6*h:=by
  change 3*(m:Q)<=6*(D:Q);exact_mod_cast (show 3*(m:ℤ)<=6*(D:ℤ) by omega)
 by_cases hmp_lo4:3*mp<=4*D
 . have u:0<=84*(6*h-g)*(15*(h+1)*(h+3)+2*((6*h-g)+g+21)) -
    (h+4)*((6*h-g)+g+21)*(56*(6*h-g)+75*(6*h-g)):=by
    have k:=S9 ((D-4:ℕ):ℤ) ((3*mp-2*D:ℕ):ℤ)
     ((4*D-3*mp:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
    have j:=R k;have l:(0:Q)<(2*(G (D-4)+4))^1:=(by positivity);have n:g=2*(G (D-4)+4)+G (3*mp-2*D):=by
     dsimp only[g];(try dsimp[G]);exact_mod_cast (show (3*mp:ℤ)=2*(((D-4:ℕ):ℤ)+4)+((3*mp-2*D:ℕ):ℤ) by omega)
    have p:0<=(2*(G (D-4)+4))^1*(84*(6*h-g)*(15*(h+1)*(h+3)+2*((6*h-g)+g+21)) -
     (h+4)*((6*h-g)+g+21)*(56*(6*h-g)+75*(6*h-g))):=by
     rw[q,n];exact O j (by push_cast;ring)
    exact nonneg_of_mul_nonneg_right p l
   have r:6*h-g<=3*(m:Q):=by
    change 6*(D:Q)-3*(mp:Q)<=3*(m:Q);exact_mod_cast (show 6*(D:ℤ)-3*(mp:ℤ)<=3*(m:ℤ) by omega)
   exact Ii (by linarith) r t (by rw[<- i];exact u) (by rw[<- i];exact s)
 . push Not at hmp_lo4;have v:0<=84*(2*h)*(15*(h+1)*(h+3)+2*(2*h+g+21)) -
    (h+4)*(2*h+g+21)*(56*(2*h)+75*(6*h-g)):=by
    have k:=Sa ((D-4:ℕ):ℤ) ((3*mp-4*D:ℕ):ℤ)
     ((6*D-3*mp:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
    have j:=R k;have l:(0:Q)<(2*(G (D-4)+4))^2:=(by positivity);have n:g=4*(G (D-4)+4)+G (3*mp-4*D):=by
     dsimp only[g];(try dsimp[G]);exact_mod_cast (show (3*mp:ℤ)=4*(((D-4:ℕ):ℤ)+4)+((3*mp-4*D:ℕ):ℤ) by omega)
    have p:0<=(2*(G (D-4)+4))^2*(84*(2*h)*(15*(h+1)*(h+3)+2*(2*h+g+21)) -
     (h+4)*(2*h+g+21)*(56*(2*h)+75*(6*h-g))):=by
     rw[q,n];exact O j (by push_cast;ring)
    exact nonneg_of_mul_nonneg_right p l
   have r:2*h<=3*(m:Q):=by
    change 2*(D:Q)<=3*(m:Q);exact_mod_cast (show 2*(D:ℤ)<=3*(m:ℤ) by omega)
   exact Ii (by linarith) r t (by rw[<- i];exact v) (by rw[<- i];exact s)
lemma K7 (m mp D:ℕ) (c:4<=D) (d:2*D<3*m) (a:2*D<3*mp) (e:3*m<5*D) (b:mp<2*D) (f:2*D<=m+mp) : 0<=210*(3*(mp:Q))*(15*((D:Q)+1)*((D:Q)+3)+2*(3*(m:Q)+3*(mp:Q)+21)) - ((D:Q)+4)*(3*(m:Q)+3*(mp:Q)+21)*(225*(3*(mp:Q))+56*(15*(D:Q)-3*(3*(m:Q)))):=by
 set g:Q:=(D:Q);set h:Q:=3*(m:Q);have p:g=G (D-4)+4:=by dsimp only[g];(try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
 have i:∀ y:Q,210*y*(15*(g+1)*(g+3)+2*(h+y+21)) -
  (g+4)*(h+y+21)*(225*y+56*(15*g-3*h))=
  (420-225*(g+4))*y^2+(210*(15*(g+1)*(g+3)+2*(h+21)) -
   (g+4)*(225*(h+21)+56*(15*g-3*h)))*y+
   (-(g+4)*(h+21)*(56*(15*g-3*h))):=fun y=> by ring
 have s:0<=210*(6*g)*(15*(g+1)*(g+3)+2*(h+6*g+21)) -
  (g+4)*(h+6*g+21)*(225*(6*g)+56*(15*g-3*h)):=by
  have k:=S8 ((D-4:ℕ):ℤ) ((3*m-2*D:ℕ):ℤ)
   ((5*D-3*m:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
  have j:=R k;have l:(0:Q)<(3*(G (D-4)+4))^2:=(by positivity);have q:h=2*(G (D-4)+4)+G (3*m-2*D):=by
   dsimp only[h];(try dsimp[G]);exact_mod_cast (show (3*m:ℤ)=2*(((D-4:ℕ):ℤ)+4)+((3*m-2*D:ℕ):ℤ) by omega)
  have n:0<=(3*(G (D-4)+4))^2*(210*(6*g)*(15*(g+1)*(g+3)+2*(h+6*g+21)) -
   (g+4)*(h+6*g+21)*(225*(6*g)+56*(15*g-3*h))):=by
   rw[p,q];exact O j (by push_cast;ring)
  exact nonneg_of_mul_nonneg_right n l
 rw[i];have w:(4:Q)<=g:=by dsimp only[g];exact_mod_cast c
 have t:3*(mp:Q)<=6*g:=by
  change 3*(mp:Q)<=6*(D:Q);exact_mod_cast (show 3*(mp:ℤ)<=6*(D:ℤ) by omega)
 by_cases hm_lo4:3*m<=4*D
 . have u:0<=210*(6*g-h)*(15*(g+1)*(g+3)+2*(h+(6*g-h)+21)) -
    (g+4)*(h+(6*g-h)+21)*(225*(6*g-h)+56*(15*g-3*h)):=by
    have k:=S6 ((D-4:ℕ):ℤ) ((3*m-2*D:ℕ):ℤ)
     ((4*D-3*m:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
    have j:=R k;have l:(0:Q)<(2*(G (D-4)+4))^1:=(by positivity);have q:h=2*(G (D-4)+4)+G (3*m-2*D):=by
     dsimp only[h];(try dsimp[G]);exact_mod_cast (show (3*m:ℤ)=2*(((D-4:ℕ):ℤ)+4)+((3*m-2*D:ℕ):ℤ) by omega)
    have n:0<=(2*(G (D-4)+4))^1*(210*(6*g-h)*(15*(g+1)*(g+3)+2*(h+(6*g-h)+21)) -
     (g+4)*(h+(6*g-h)+21)*(225*(6*g-h)+56*(15*g-3*h))):=by
     rw[p,q];exact O j (by push_cast;ring)
    exact nonneg_of_mul_nonneg_right n l
   have r:6*g-h<=3*(mp:Q):=by
    change 6*(D:Q)-3*(m:Q)<=3*(mp:Q);exact_mod_cast (show 6*(D:ℤ)-3*(m:ℤ)<=3*(mp:ℤ) by omega)
   exact Ii (by linarith) r t (by rw[<- i];exact u) (by rw[<- i];exact s)
 . push Not at hm_lo4;have v:0<=210*(2*g)*(15*(g+1)*(g+3)+2*(h+2*g+21)) -
    (g+4)*(h+2*g+21)*(225*(2*g)+56*(15*g-3*h)):=by
    have k:=S7 ((D-4:ℕ):ℤ) ((3*m-4*D:ℕ):ℤ)
     ((5*D-3*m:ℕ):ℤ) (by omega) (by omega) (by omega) (by omega)
    have j:=R k;have l:(0:Q)<(1*(G (D-4)+4))^2:=(by positivity);have q:h=4*(G (D-4)+4)+G (3*m-4*D):=by
     dsimp only[h];(try dsimp[G]);exact_mod_cast (show (3*m:ℤ)=4*(((D-4:ℕ):ℤ)+4)+((3*m-4*D:ℕ):ℤ) by omega)
    have n:0<=(1*(G (D-4)+4))^2*(210*(2*g)*(15*(g+1)*(g+3)+2*(h+2*g+21)) -
     (g+4)*(h+2*g+21)*(225*(2*g)+56*(15*g-3*h))):=by
     rw[p,q];exact O j (by push_cast;ring)
    exact nonneg_of_mul_nonneg_right n l
   have r:2*g<=3*(mp:Q):=by
    change 2*(D:Q)<=3*(mp:Q);exact_mod_cast (show 2*(D:ℤ)<=3*(mp:ℤ) by omega)
   exact Ii (by linarith) r t (by rw[<- i];exact v) (by rw[<- i];exact s)
lemma H5 (m mp D p q:ℕ) (e:4<=D) (c:2*D<3*m) (a:2*D<3*mp) (d:m<2*D) (b:mp<2*D) (f:2*D<=m+mp) (g:p+q=D) (j:1<=q) (k:2<=m-p) (l:2<=mp-q) (h:q*m<=p*mp) (i:5*p<=3*m) : ((D:Q)+4)* ((p:Q)*((p:Q)+G (m-p))/((G (m-p)+1)*((p:Q)+2*G (m-p)))+ (q:Q)*((q:Q)+G (mp-q))/((G (mp-q)+1)*((q:Q)+2*G (mp-q))))<= 2+5*G (D+1)*G (D+3)/G (m+mp+7):=by
 set s:ℕ:=m-p;set t:ℕ:=mp-q;have h8:m=p+s:=(by omega);have h4:mp=q+t:=(by omega);have h5:2*q<=mp:=(by nlinarith);have v:(0:Q)<(m:Q):=(by exact_mod_cast (show 0< m by omega));have n:(0:Q)<(mp:Q):=(by exact_mod_cast (show 0< mp by omega));have w:(0:Q)<G (m+mp+7):=(by positivity);have hg:(p:Q)*((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))<=25*(p:Q)/(14*(m:Q)):=by
  have hh:(m:Q)=(p:Q)+(s:Q):=(by exact_mod_cast h8);rw[<- hh,div_le_div_iff₀ (by positivity) (by positivity)];have h1:2*(m:Q)<=5*((s:Q)+1):=(by exact_mod_cast (show 2*m<=5*(s+1) by omega));have h2:7*(m:Q)<=5*((p:Q)+2*(s:Q)):=(by exact_mod_cast (show 7*m<=5*(p+2*s) by omega));have hi:14*(m:Q)^2<=25*(((s:Q)+1)*((p:Q)+2*(s:Q))):=(by nlinarith);have hj:(0:Q)<=(p:Q):=(by positivity);nlinarith
 have hk:(q:Q)*((q:Q)+(t:Q))/(((t:Q)+1)*((q:Q)+2*(t:Q)))<=4*(q:Q)/(3*(mp:Q)):=by
  have hd:(mp:Q)=(q:Q)+(t:Q):=(by exact_mod_cast h4);rw[<- hd,div_le_div_iff₀ (by positivity) (by positivity)];have h1:(mp:Q)<=2*((t:Q)+1):=(by exact_mod_cast (show mp<=2*(t+1) by omega));have h2:3*(mp:Q)<=2*((q:Q)+2*(t:Q)):=(by exact_mod_cast (show 3*mp<=2*(q+2*t) by omega));have hi:3*(mp:Q)^2<=4*(((t:Q)+1)*((q:Q)+2*(t:Q))):=(by nlinarith);have hl:(0:Q)<=(q:Q):=(by positivity);nlinarith
 suffices hlin:((D:Q)+4)*(25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q)))<=2+5*G (D+1)*G (D+3)/G (m+mp+7) by
  have r:(0:Q)<=(D:Q)+4:=(by positivity);nlinarith
 have h9:(p:Q)+(q:Q)=(D:Q):=by exact_mod_cast g
 by_cases hslope:25/(14*(m:Q))<=4/(3*(mp:Q))
 ·
  have u:25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q))<=25*(2*(D:Q)-(mp:Q))/(28*(m:Q))+2/3:=by
   have hm:(q:Q)<=(mp:Q)/2:=by
    have:2*(q:Q)<=(mp:Q):=by exact_mod_cast h5
    linarith
   have z:(25*(2*(D:Q)-(mp:Q))/(28*(m:Q))+2/3) -
    (25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q)))=
    (4/(3*(mp:Q))-25/(14*(m:Q)))*((mp:Q)/2-(q:Q)):=by
    have ha:(p:Q)=(D:Q)-(q:Q):=(by linarith);rw[ha];field_simp[v.ne',n.ne'];ring
   have y:0<=(4/(3*(mp:Q))-25/(14*(m:Q)))*((mp:Q)/2-(q:Q)):=mul_nonneg (by linarith) (by linarith);linarith
  suffices hG:0<=84*(3*(m:Q))*(15*((D:Q)+1)*((D:Q)+3)+2*(3*(m:Q)+3*(mp:Q)+21)) -
   ((D:Q)+4)*(3*(m:Q)+3*(mp:Q)+21)*(56*(3*(m:Q))+75*(6*(D:Q)-3*(mp:Q))) by
   have x:(2+5*G (D+1)*G (D+3)/G (m+mp+7)) -
    ((D:Q)+4)*(25*(2*(D:Q)-(mp:Q))/(28*(m:Q))+2/3)=
    (84*(3*(m:Q))*(15*((D:Q)+1)*((D:Q)+3)+2*(3*(m:Q)+3*(mp:Q)+21)) -
     ((D:Q)+4)*(3*(m:Q)+3*(mp:Q)+21)*(56*(3*(m:Q))+75*(6*(D:Q)-3*(mp:Q)))) /
    (756*(m:Q)*G (m+mp+7)):=by
    push_cast;field_simp[v.ne',w.ne'];ring
   have y:0<=(2+5*G (D+1)*G (D+3)/G (m+mp+7)) -
    ((D:Q)+4)*(25*(2*(D:Q)-(mp:Q))/(28*(m:Q))+2/3):=by
    rw[x];exact div_nonneg hG (by positivity)
   have r:(0:Q)<=(D:Q)+4:=(by positivity);nlinarith
  exact K6 m mp D e c a d b f
 . push Not at hslope
   by_cases h3m5D:5*D<=3*m
   ·
    have u:25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q))<=15/14:=by
     have h1:25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q))<=25*(D:Q)/(14*(m:Q)):=by
      have z:25*(D:Q)/(14*(m:Q)) -
       (25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q)))=
       (25/(14*(m:Q))-4/(3*(mp:Q)))*(q:Q):=by
       have:(D:Q)=(p:Q)+(q:Q):=h9.symm
       rw[this];field_simp[v.ne',n.ne'];ring
      have y:0<=(25/(14*(m:Q))-4/(3*(mp:Q)))*(q:Q):=mul_nonneg (by linarith) (by positivity);linarith
     have h2:25*(D:Q)/(14*(m:Q))<=15/14:=by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)]
      have:5*(D:Q)<=3*(m:Q):=by exact_mod_cast h3m5D
      linarith
     linarith
    have h6:5*G (D+1)*G (D+3)/(4*(D:Q)+5)<=5*G (D+1)*G (D+3)/G (m+mp+7):=by
     rw[div_le_div_iff₀ (by positivity) w];have hn:G (m+mp+7)<=4*(D:Q)+5:=by
      exact_mod_cast (show m+mp+7<=4*D+5 by omega)
     have hq:(0:Q)<=5*G (D+1)*G (D+3):=(by positivity);nlinarith
    have ho:((D:Q)+4)*(15/14)<=2+5*G (D+1)*G (D+3)/(4*(D:Q)+5):=by
     have hb:=S5 ((D-4:ℕ):ℤ) (by omega);have h7:=R hb;have eD:(D:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
     have he:(0:Q)<14*(4*(D:Q)+5):=(by positivity);have x:(2+5*G (D+1)*G (D+3)/(4*(D:Q)+5)) -
      ((D:Q)+4)*(15/14)=
      (70*((D:Q)+1)*((D:Q)+3)+28*(4*(D:Q)+5)-15*((D:Q)+4)*(4*(D:Q)+5)) /
      (14*(4*(D:Q)+5)):=by
      push_cast;field_simp[show (4*(D:Q)+5) ≠ 0 by positivity];ring
     have hf:0<=70*((D:Q)+1)*((D:Q)+3)+28*(4*(D:Q)+5) -
      15*((D:Q)+4)*(4*(D:Q)+5):=by
      rw[eD];exact O h7 (by push_cast;ring)
     have y:0<=(2+5*G (D+1)*G (D+3)/(4*(D:Q)+5)) -
      ((D:Q)+4)*(15/14):=by
      rw[x];exact div_nonneg hf he.le
     linarith
    have r:(0:Q)<=(D:Q)+4:=(by positivity);nlinarith only[u,h6,ho,r]
   . push Not at h3m5D;have u:25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q))<=15/14+4*(5*(D:Q)-3*(m:Q))/(15*(mp:Q)):=by
      have hp:(p:Q)<=3*(m:Q)/5:=by
       have:5*(p:Q)<=3*(m:Q):=by exact_mod_cast i
       linarith
      have z:(15/14+4*(5*(D:Q)-3*(m:Q))/(15*(mp:Q))) -
       (25*(p:Q)/(14*(m:Q))+4*(q:Q)/(3*(mp:Q)))=
       (25/(14*(m:Q))-4/(3*(mp:Q)))*(3*(m:Q)/5-(p:Q)):=by
       have hc:(q:Q)=(D:Q)-(p:Q):=(by linarith);rw[hc];field_simp[v.ne',n.ne'];ring
      have y:0<=(25/(14*(m:Q))-4/(3*(mp:Q)))*(3*(m:Q)/5-(p:Q)):=mul_nonneg (by linarith) (by linarith);linarith
     have hF:=K7 m mp D e c a h3m5D b f;have x:(2+5*G (D+1)*G (D+3)/G (m+mp+7)) -
      ((D:Q)+4)*(15/14+4*(5*(D:Q)-3*(m:Q))/(15*(mp:Q)))=
      (210*(3*(mp:Q))*(15*((D:Q)+1)*((D:Q)+3)+2*(3*(m:Q)+3*(mp:Q)+21)) -
       ((D:Q)+4)*(3*(m:Q)+3*(mp:Q)+21)*(225*(3*(mp:Q))+56*(15*(D:Q)-3*(3*(m:Q))))) /
      (1890*(mp:Q)*G (m+mp+7)):=by
      have h0:G (m+mp+7) ≠ 0:=w.ne';have h1:G (D+1)=(D:Q)+1:=by push_cast;ring
      have h2:G (D+3)=(D:Q)+3:=by push_cast;ring
      have h3:G (m+mp+7)=(m:Q)+(mp:Q)+7:=by push_cast;ring
      rw[h1,h2];rw[h3]at h0 ⊢;field_simp[n.ne',h0];ring
     have y:0<=(2+5*G (D+1)*G (D+3)/G (m+mp+7)) -
      ((D:Q)+4)*(15/14+4*(5*(D:Q)-3*(m:Q))/(15*(mp:Q))):=by
      rw[x];exact div_nonneg hF (by positivity)
     have r:(0:Q)<=(D:Q)+4:=(by positivity);nlinarith only[u,y,r]
lemma Xl (m mp D p q:ℕ) (e:4<=D) (b:2*D<3*m) (d:2*D<3*mp) (f:m<2*D) (a:mp<2*D) (h:2*D<=m+mp) (g:p+q=D) (i:1<=q) (j:2<=m-p) (k:2<=mp-q) (c:q*m<=p*mp) (l:5*p<=3*m) : G (D+1)*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (p+2)*G (m-p)/G (2*m-p)+ G (q+2)*G (mp-q)/G (2*mp-q))* ((p:Q)*G (2*m+1-p)/G (m+1-p)+ (q:Q)*G (2*mp+1-q)/G (mp+1-q)):=by
 set s:ℕ:=m-p;set t:ℕ:=mp-q;have h0:m=p+s:=(by omega);have y:mp=q+t:=(by omega);have n:(0:Q)<(s:Q)+1:=(by positivity);have r:(0:Q)<(t:Q)+1:=(by positivity);have u:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have v:(0:Q)<(q:Q)+2*(t:Q):=(by positivity);have h1:=Or (p:Q) (q:Q) (s:Q) (t:Q)
  n.ne' r.ne' u.ne' v.ne'
 have w :
  (G (p+2)*G (m-p)/G (2*m-p)+G (q+2)*G (mp-q)/G (2*mp-q))*
  ((p:Q)*G (2*m+1-p)/G (m+1-p)+(q:Q)*G (2*mp+1-q)/G (mp+1-q))=
  (((p:Q)+2)*(s:Q)/((p:Q)+2*(s:Q))+((q:Q)+2)*(t:Q)/((q:Q)+2*(t:Q)))*
  ((p:Q)*((p:Q)+2*(s:Q)+1)/((s:Q)+1)+(q:Q)*((q:Q)+2*(t:Q)+1)/((t:Q)+1)):=by
  have e1:G (2*m-p)=(p:Q)+2*(s:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*m-p:ℕ):ℤ)=(p:ℤ)+2*(s:ℤ) by omega)
  have e2:G (2*mp-q)=(q:Q)+2*(t:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*mp-q:ℕ):ℤ)=(q:ℤ)+2*(t:ℤ) by omega)
  have e3:G (2*m+1-p)=(p:Q)+2*(s:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((2*m+1-p:ℕ):ℤ)=(p:ℤ)+2*(s:ℤ)+1 by omega)
  have e4:G (2*mp+1-q)=(q:Q)+2*(t:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=(q:ℤ)+2*(t:ℤ)+1 by omega)
  have e5:G (m+1-p)=(s:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((m+1-p:ℕ):ℤ)=(s:ℤ)+1 by omega)
  have e6:G (mp+1-q)=(t:Q)+1:=by (try dsimp[G]);exact_mod_cast (show ((mp+1-q:ℕ):ℤ)=(t:ℤ)+1 by omega)
  rw[e1,e2,e3,e4,e5,e6];push_cast;rfl
 rw[w,h1];have x:(p:Q)+(q:Q)=(D:Q):=by (try dsimp[G]);exact_mod_cast g
 have z:=Sg m mp D p q e b a h g i j k c l;have h2:=H5 m mp D p q e b d f a h g i j k c l;have h5:11<=15*G (D+1)*G (D+3)/G (D+2)^2-3:=by
  rw[le_sub_iff_add_le,le_div_iff₀ (by positivity)];have h3:(4:Q)<=(D:Q):=(by exact_mod_cast e);push_cast;nlinarith
 have h4:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))=(D:Q)*((D:Q)+4)+3 -
  15*G (D+1)*G (D+3)/G (D+2)^2 -
  5*G (D+1)*G (D+3)/G (m+mp+7):=by
  push_cast;ring
 rw[x];linarith
lemma Hj (m D q:ℕ) (a:2*D<3*m) (b:m+q=D) (c:1<=q) : G (D+1)*G (D+3)*(1-15/G (D+2)^2)<= (G (q+2)^2*(D:Q)/(G (q+1)*G (2*D+q)))* ((m:Q)*G (m+1)+2*(q:Q)):=by
 have e:=Kl ((q-1:ℕ):ℤ) ((m-2*q-1:ℕ):ℤ) (by omega) (by omega);have d:=R e;have f:(0:Q)<G (D+2)^2*G (q+1)*G (2*D+q):=(by positivity);have g:(G (q+2)^2*(D:Q)/(G (q+1)*G (2*D+q)))*((m:Q)*G (m+1)+2*(q:Q)) -
  G (D+1)*G (D+3)*(1-15/G (D+2)^2)=
  (G (q+2)^2*(D:Q)*((m:Q)*G (m+1)+2*(q:Q))*G (D+2)^2 -
   G (D+1)*G (D+3)*(G (D+2)^2-15)*G (q+1)*G (2*D+q)) /
  (G (D+2)^2*G (q+1)*G (2*D+q)):=by
  have i:G (D+2) ≠ 0:=(by positivity);have j:G (q+1) ≠ 0:=(by positivity);have k:G (2*D+q) ≠ 0:=(by positivity);field_simp[i,j,k]
 rw[<- sub_nonneg,g];refine div_nonneg ?_ f.le;have h:(q:Q)=G (q-1)+1:=by (try dsimp[G]);exact_mod_cast (show (q:ℤ)=((q-1:ℕ):ℤ)+1 by omega)
 have l:(m:Q)=2*G (q-1)+G (m-2*q-1)+3:=by
  (try dsimp[G]);exact_mod_cast (show (m:ℤ)=2*((q-1:ℕ):ℤ)+((m-2*q-1:ℕ):ℤ)+3 by omega)
 have n:(D:Q)=3*G (q-1)+G (m-2*q-1)+4:=by
  (try dsimp[G]);exact_mod_cast (show (D:ℤ)=3*((q-1:ℕ):ℤ)+((m-2*q-1:ℕ):ℤ)+4 by omega)
 push_cast;rw[h,l,n];exact O d (by push_cast;ring)
lemma H6 (m D q:ℕ) (b:4<=D) (a:2*D<3*m) (c:m-1+q=D) (d:1<=q) : G (D+1)*G (D+3)* (1-15/G (D+2)^2-5/G (2*D+m+6))<= (G (m-1)/(m:Q)+G (q+2)*G (D-1)/G (2*D+q-2))* (G (m-1)*G (m+2)/2+2*(q:Q)):=by
 have g:(0:Q)<2*(m:Q)*G (2*D+q-2)*G (D+2)^2*G (2*D+m+6):=by
  have:0< m:=by omega
  have:0<2*D+q-2:=by omega
  positivity
 have h:(G (m-1)/(m:Q)+G (q+2)*G (D-1)/G (2*D+q-2))*(G (m-1)*G (m+2)/2+2*(q:Q)) -
  G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (2*D+m+6))=
  (((G (m-1)*G (2*D+q-2)+(m:Q)*G (q+2)*G (D-1))*(G (m-1)*G (m+2)+4*(q:Q))*G (D+2)^2*G (2*D+m+6) -
   G (D+1)*G (D+3)*((G (D+2)^2-15)*G (2*D+m+6)-5*G (D+2)^2)*(2*(m:Q)*G (2*D+q-2)))) /
  (2*(m:Q)*G (2*D+q-2)*G (D+2)^2*G (2*D+m+6)):=by
  have r:(m:Q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show m ≠ 0 by omega)
  have s:G (2*D+q-2) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*D+q-2 ≠ 0 by omega)
  have t:G (D+2) ≠ 0:=(by positivity);have u:G (2*D+m+6) ≠ 0:=(by positivity);field_simp[r,s,t,u];ring
 rw[<- sub_nonneg,h];refine div_nonneg ?_ g.le;have j:G (m-1)=(m:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
 have k:G (D-1)=(D:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((D-1:ℕ):ℤ)=(D:ℤ)-1 by omega)
 have i:G (2*D+q-2)=2*(D:Q)+(q:Q)-2:=by
  (try dsimp[G]);exact_mod_cast (show ((2*D+q-2:ℕ):ℤ)=2*(D:ℤ)+(q:ℤ)-2 by omega)
 rw[j,k,i]
 by_cases hq1':q=1
 . have f:=Sw ((D-4:ℕ):ℤ) (by omega);have e:=R f;have l:(D:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
   have n:(m:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (m:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
   push_cast;rw[hq1',l,n];exact O e (by push_cast;ring)
 . have f:=Sx ((q-2:ℕ):ℤ) ((m-(2*q-1):ℕ):ℤ) (by omega) (by omega);have e:=R f;have p:(q:Q)=G (q-2)+2:=by (try dsimp[G]);exact_mod_cast (show (q:ℤ)=((q-2:ℕ):ℤ)+2 by omega)
   have n:(m:Q)=2*G (q-2)+G (m-(2*q-1))+3:=by
    (try dsimp[G]);exact_mod_cast (show (m:ℤ)=2*((q-2:ℕ):ℤ)+((m-(2*q-1):ℕ):ℤ)+3 by omega)
   have l:(D:Q)=3*G (q-2)+G (m-(2*q-1))+4:=by
    (try dsimp[G]);exact_mod_cast (show (D:ℤ)=3*((q-2:ℕ):ℤ)+((m-(2*q-1):ℕ):ℤ)+4 by omega)
   push_cast;rw[p,n,l];exact O e (by push_cast;ring)
lemma Kt (m mp D:ℕ) (c:4<=D) (a:2*D<3*mp) (d:m<2*D) (b:mp<2*D) (e:2*D<=m+mp) (f:D<=m) :
 let al_p:Q:=if D< m then
  (if m<=D/\D=m-1 then (D:Q)/G (D+1)
   else (if mp<=D/\0=mp then (G (D+2))^2/G (D+1) else (G (D+2)))*G (m-D)/G (2*m-D)) else 0
 let al_q:Q:=if 0< mp then
  (if mp<=D/\0=mp-1 then (0:Q)/G (0+1)
   else (if m<=D/\D=m then (G (0+2))^2/G (0+1) else (G (0+2)))*G (mp-0)/G (2*mp-0)) else 0
 let be_p:Q:=if 1<=D then (D:Q)*G (2*m+1-D)/G (m+1-D) else 0
 let be_q:Q:=if 1<=0 then (0:Q)*G (2*mp+1-0)/G (mp+1-0) else 0
 G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=(al_p+al_q)*(be_p+be_q):=by
 intro al_p al_q be_p be_q;have h:0< mp:=(by omega);have h0:0<=al_p:=by dsimp only[al_p];split_ifs<;> positivity
 have h3:0<=be_q:=by dsimp only[be_q];split_ifs;all_goals positivity
 by_cases hmeq:m=D
 . have u:al_q=2:=by
    dsimp only[al_q];rw[if_pos h,if_neg (by omega),if_pos ⟨by omega,by omega⟩];simp only[zero_add,Nat.sub_zero];have v:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp
   have g:be_p=(D:Q)*G (D+1):=by
    dsimp only[be_p];rw[if_pos (by omega),hmeq];rw[show 2*D+1-D=D+1 by omega,show D+1-D=1 by omega];simp
   have i:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=G (D+1)*G (D+3):=by
    have h1:1-15/G (D+2)^2-5/G (m+mp+7)<=1:=by
     linarith [show (0:Q)<=15/G (D+2)^2 by positivity,show (0:Q)<=5/G (m+mp+7) by positivity]
    have h2:=mul_le_mul_of_nonneg_left h1 (by positivity:(0:Q)<=G (D+1)*G (D+3));rwa[mul_one]at h2
   have q:2*((D:Q)*G (D+1))<=(al_p+2)*((D:Q)*G (D+1)+be_q):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity);rw[u,g];have w:(4:Q)<=(D:Q):=(by exact_mod_cast c);push_cast at i q ⊢;nlinarith only[i,q,w]
 . set s:ℕ:=m-D;have h6:1<=s:=(by omega);have j:al_p=G (D+2)*(s:Q)/G (D+2*s):=by
    dsimp only[al_p];rw[if_pos (by omega),if_neg (by omega),if_neg (by omega)];rw[show 2*m-D=D+2*s by omega]
   have p:al_q=1:=by
    dsimp only[al_q];rw[if_pos h,if_neg (by omega),if_neg (by omega)];simp only[zero_add,Nat.sub_zero];have v:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp
   have g:be_p=(D:Q)*G (D+2*s+1)/G (s+1):=by
    dsimp only[be_p];rw[if_pos (by omega)];rw[show 2*m+1-D=D+2*s+1 by omega,show m+1-D=s+1 by omega]
   have t:(D:Q)*G (D+3)<=(al_p+al_q)*be_p:=by
    rw[j,p,g];have x:(0:Q)<G (D+2*s):=(by positivity);have y:(0:Q)<G (s+1):=(by positivity);have z:(G (D+2)*(s:Q)/G (D+2*s)+1)*((D:Q)*G (D+2*s+1)/G (s+1))=((G (D+2)*(s:Q)+G (D+2*s))*(D:Q)*G (D+2*s+1)) /
     (G (D+2*s)*G (s+1)):=by
     field_simp[x.ne',y.ne']
    rw[z,le_div_iff₀ (mul_pos x y)];have ha:(G (D+2)*(s:Q)+G (D+2*s))*(D:Q)*G (D+2*s+1) -
     (D:Q)*G (D+3)*(G (D+2*s)*G (s+1))=
     2*(D:Q)*((s:Q)-1)*((D:Q)+(s:Q)):=by push_cast;ring
    have hb:0<=2*(D:Q)*((s:Q)-1)*((D:Q)+(s:Q)):=by
     have h8:(1:Q)<=(s:Q):=(by exact_mod_cast h6);exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
   have i:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=(D:Q)*G (D+3):=by
    have hc:(1:Q)<=5*G (D+1)/G (m+mp+7):=by
     rw[one_le_div (by positivity)];exact_mod_cast (show m+mp+7<=5*(D+1) by omega)
    have k:(0:Q)<=15/G (D+2)^2:=(by positivity);have l:(0:Q)<=G (D+3):=(by positivity);have r:G (D+1)*(1-15/G (D+2)^2-5/G (m+mp+7))<=(D:Q):=by
     have h7:G (D+1)*(5/G (m+mp+7))=5*G (D+1)/G (m+mp+7):=(by ring);have n:(0:Q)<=G (D+1):=(by positivity);have h9:(0:Q)<=G (D+1)*(15/G (D+2)^2):=mul_nonneg n k;have h4:G (D+1)=(D:Q)+1:=by push_cast;ring
     linarith [show (G (D+1))*(1-15/G (D+2)^2-5/G (m+mp+7))=G (D+1)-G (D+1)*(15/G (D+2)^2) -
      G (D+1)*(5/G (m+mp+7)) by ring]
    have:=mul_le_mul_of_nonneg_right r l
    linarith [show (G (D+1))*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))=(G (D+1)*(1-15/G (D+2)^2-5/G (m+mp+7)))*G (D+3) by ring]
   have h5:0<=al_q:=by rw[p];norm_num
   have q:(al_p+al_q)*be_p<=(al_p+al_q)*(be_p+be_q):=mul_le_mul_of_nonneg_left (by linarith) (by linarith);linarith
lemma Hk (m mp D p q:ℕ) (f:4<=D) (a:2*D<3*m) (b:2*D<3*mp) (e:m<2*D) (c:mp<2*D) (g:2*D<=m+mp) (h:p+q=D) (i:p<=m) (j:q<=mp) (d:q*m<=p*mp) :
 let al_p:Q:=if p< m then
  (if m<=D/\p=m-1 then (p:Q)/G (p+1)
   else (if mp<=D/\q=mp then (G (p+2))^2/G (p+1) else (G (p+2)))*G (m-p)/G (2*m-p)) else 0
 let al_q:Q:=if q< mp then
  (if mp<=D/\q=mp-1 then (q:Q)/G (q+1)
   else (if m<=D/\p=m then (G (q+2))^2/G (q+1) else (G (q+2)))*G (mp-q)/G (2*mp-q)) else 0
 let be_p:Q:=if 1<=p then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0
 let be_q:Q:=if 1<=q then (q:Q)*G (2*mp+1-q)/G (mp+1-q) else 0
 G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=(al_p+al_q)*(be_p+be_q):=by
 intro al_p al_q be_p be_q;have x:1<=p:=by
  by_contra hc;have hi:p=0:=(by omega);have hj:q=D:=(by omega);rw[hi,hj]at d;simp at d;omega
 have hd:2*q<=mp:=(by nlinarith);have l:q< mp:=(by omega);have he:2*(q:Q)<=be_q:=by
  dsimp only[be_q]
  by_cases r:1<=q
  . rw[if_pos r,le_div_iff₀ (by exact_mod_cast (show 0< mp+1-q by omega))];have h1:2*(mp+1-q)<=2*mp+1-q:=(by omega);have h2:2*q*(mp+1-q)<=q*(2*mp+1-q):=(by nlinarith);exact_mod_cast h2
  . rw[if_neg r,show q=0 by omega];simp
 have y:0<=al_q:=by dsimp only[al_q];split_ifs<;> positivity
 have hf:0<=al_p:=by dsimp only[al_p];split_ifs<;> positivity
 have hg:0<=be_p:=by dsimp only[be_p];split_ifs;all_goals positivity
 have hh:0<=be_q:=by dsimp only[be_q];split_ifs;all_goals positivity
 by_cases hq0:q=0
 . subst hq0;have hk:p=D:=(by omega);subst hk;exact Kt m mp p f b e c g i
 . have r:1<=q:=by omega
   by_cases hpm_eq:p=m
   ·
    have h8:al_p=0:=by dsimp only[al_p];rw[if_neg (by omega)]
    have k:be_p=(m:Q)*G (m+1):=by
     dsimp only[be_p];rw[if_pos x,hpm_eq];rw[show 2*m+1-m=m+1 by omega,show m+1-m=1 by omega];simp
    have u:G (q+2)^2*(D:Q)/(G (q+1)*G (2*D+q))<=al_q:=by
     dsimp only[al_q];rw[if_pos l,if_neg (by omega),if_pos ⟨by omega,hpm_eq⟩];have hl:G (q+2)^2/G (q+1)*G (mp-q)/G (2*mp-q)=G (q+2)^2*G (mp-q)/(G (q+1)*G (2*mp-q)):=(by ring);rw[hl,div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (by exact_mod_cast (show 0<2*mp-q by omega)))];have v:D*(2*mp-q)<=(mp-q)*(2*D+q):=by
      have:D<=mp-q:=by omega
      have h1:2*mp-q=2*(mp-q)+q:=(by omega);rw[h1];nlinarith
     have t:(D:Q)*G (2*mp-q)<=G (mp-q)*G (2*D+q):=by
      (try dsimp[G]);exact_mod_cast v
     have w:(0:Q)<=G (q+2)^2*G (q+1):=(by positivity);have h9:=mul_le_mul_of_nonneg_left t w;linarith [show (G (q+2))^2*(D:Q)*(G (q+1)*G (2*mp-q))=G (q+2)^2*G (q+1)*((D:Q)*G (2*mp-q)) by ring,show (G (q+2))^2*G (mp-q)*(G (q+1)*G (2*D+q))=G (q+2)^2*G (q+1)*(G (mp-q)*G (2*D+q)) by ring]
    have h5:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=G (D+1)*G (D+3)*(1-15/G (D+2)^2):=by
     have hn:(0:Q)<=5/G (m+mp+7):=(by positivity);nlinarith [show (0:Q)<=G (D+1)*G (D+3) by positivity]
    have s:=Hj m D q a (by omega) r;rw[h8,zero_add,k];have h6:=mul_le_mul u (show (m:Q)*G (m+1)+2*(q:Q)<=(m:Q)*G (m+1)+be_q by linarith) (by positivity) y;linarith
   . by_cases hs1:m-p=1
     ·
      have hm:m<=D:=(by omega);have n:al_p=G (m-1)/(m:Q):=by
       dsimp only[al_p];rw[if_pos (by omega),if_pos ⟨hm,by omega⟩];rw[show p=m-1 by omega,show m-1+1=m by omega]
      have k:be_p=G (m-1)*G (m+2)/2:=by
       dsimp only[be_p];rw[if_pos x];rw[show p=m-1 by omega,show 2*m+1-(m-1)=m+2 by omega,show m+1-(m-1)=2 by omega];norm_num
      have u:G (q+2)*G (D-1)/G (2*D+q-2)<=al_q:=by
       dsimp only[al_q];have h7:¬ (mp<=D/\q=mp-1):=(by omega);rw[if_pos l,if_neg h7,if_neg (by omega)]
       rw[div_le_div_iff₀ (by exact_mod_cast (show 0<2*D+q-2 by omega))
        (by exact_mod_cast (show 0<2*mp-q by omega))]
       have v:(D-1)*(2*mp-q)<=(mp-q)*(2*D+q-2):=by
        have h1:D-1<=mp-q:=(by omega);have h2:2*mp-q=2*(mp-q)+q:=(by omega);have h3:2*D+q-2=2*(D-1)+q:=(by omega);rw[h2,h3];nlinarith
       have t:G (D-1)*G (2*mp-q)<=G (mp-q)*G (2*D+q-2):=by
        (try dsimp[G]);exact_mod_cast v
       have w:(0:Q)<=G (q+2):=(by positivity);have h9:=mul_le_mul_of_nonneg_left t w;linarith [show (G (q+2))*G (D-1)*G (2*mp-q)=G (q+2)*(G (D-1)*G (2*mp-q)) by ring,show (G (q+2))*G (mp-q)*G (2*D+q-2)=G (q+2)*(G (mp-q)*G (2*D+q-2)) by ring]
      have z:5/G (2*D+m+6)<=5/G (m+mp+7):=by
       rw[div_le_div_iff₀ (by positivity) (by positivity)];exact_mod_cast (show 5*(m+mp+7)<=5*(2*D+m+6) by omega)
      have h5:G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=G (D+1)*G (D+3)*(1-15/G (D+2)^2-5/G (2*D+m+6)):=mul_le_mul_of_nonneg_left (by linarith only[z]) (by positivity);have s:=H6 m D q f a (by omega) r;have h6:=mul_le_mul (show (G (m-1))/(m:Q)+G (q+2)*G (D-1)/G (2*D+q-2)<=al_p+al_q by rw[n];linarith)
       (show (G (m-1))*G (m+2)/2+2*(q:Q)<=be_p+be_q by rw[k];linarith)
       (by positivity) (by linarith)
      linarith
     ·
      have ha:2<=m-p:=(by omega);have hb:2<=mp-q:=by
       by_cases hq1':q=1
       . omega
       . omega
      have n:al_p=G (p+2)*G (m-p)/G (2*m-p):=by
       dsimp only[al_p];rw[if_pos (by omega),if_neg (by omega),if_neg (by omega)]
      have h0:al_q=G (q+2)*G (mp-q)/G (2*mp-q):=by
       dsimp only[al_q];rw[if_pos l,if_neg (by omega),if_neg (by omega)]
      have k:be_p=(p:Q)*G (2*m+1-p)/G (m+1-p):=by
       dsimp only[be_p];rw[if_pos x]
      have h4:be_q=(q:Q)*G (2*mp+1-q)/G (mp+1-q):=by
       dsimp only[be_q];rw[if_pos r]
      rw[n,h0,k,h4]
      by_cases h5p:3*m<5*p
      . exact Xk m mp D p q f a b e c g h x r ha hb d h5p
      . exact Xl m mp D p q f a b e c g h r ha hb d (by omega)
lemma Hl (u w:ℕ->ℤ)(m mp D p:ℕ) (g:4<=D) (f:m<=mp) (h:2*D<=m+mp) (e:2*D<3*m) (hp:p< D+1) (a:∀ i,m< i->u i=0) (b:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (c:∀ j,mp< j->w j=0) (d:∀ j< mp,((j+1:ℕ):ℤ)*((2*mp-j:ℕ):ℤ)*w (j+1)= ((j+2:ℕ):ℤ)*((mp-j:ℕ):ℤ)*w j) : (G (p+1)*(u (p+1):Q)*(w (D-p):Q)+ G (D+1-p)*(u p:Q)*(w (D+1-p):Q))+ (if m<=D then (if p=m then (u m:Q)*(w (D+1-m):Q) else if p=m-1 then -((u m:Q)*(w (D+1-m):Q)) else 0) else 0)+ (if mp<=D then (if p=0 then (u 1:Q)*(w D:Q) else if p=1 then -((u 1:Q)*(w D:Q)) else 0) else 0)= ((if p< m/\D-p<=mp then (if m<=D/\p=m-1 then (p:Q)/G (p+1) else (if mp<=D/\D-p=mp then (G (p+2))^2/G (p+1) else (G (p+2)))* G (m-p)/G (2*m-p)) else 0)+ (if p<=m/\D-p< mp then (if mp<=D/\D-p=mp-1 then (G (D-p))/G (D-p+1) else (if m<=D/\p=m then (G (D-p+2))^2/G (D-p+1) else (G (D-p+2)))* G (mp-(D-p))/G (2*mp-(D-p))) else 0))* ((u p:Q)*(w (D-p):Q)):=by
 have ha:3<=m:=(by omega);have l:D-p<=mp:=by omega
 by_cases hpm:p<=m
 . have q:∀ (hlt:p< m),(u (p+1):Q)=G (p+2)*G (m-p)/(G (p+1)*G (2*m-p))*(u p:Q):=fun hlt=> Gt b hlt;have n:∀ (hlt:D-p< mp),(w (D+1-p):Q)=G (D-p+2)*G (mp-(D-p)) /
    (G (D-p+1)*G (2*mp-(D-p)))*(w (D-p):Q):=by
    intro hlt;rw[show D+1-p=D-p+1 by omega];exact Gt d hlt
   have r:G (D+1-p)=G (D-p+1):=by
    (try dsimp[G]);exact_mod_cast (show D+1-p=D-p+1 by omega)
   by_cases hmpD:mp<=D
   . have z:m=D:=(by omega);have v:mp=D:=(by omega);subst z;subst v
     by_cases t:p=0
     . subst t;have h6:=q (by omega);rw[if_pos le_rfl,if_neg (by omega),if_neg (by omega),add_zero,if_pos le_rfl,if_pos rfl,if_pos ⟨by omega,by omega⟩,if_neg (by omega),if_pos ⟨le_rfl,by omega⟩,if_neg (by omega),add_zero,c (mp+1-0) (by omega),Int.cast_zero,mul_zero,add_zero,h6];simp only[Nat.sub_zero,zero_add];have h7:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp[h7];ring
     . by_cases hp1':p=1
       . subst hp1';have h8:=q (by omega);have h0:=n (by omega);rw[if_pos le_rfl,if_neg (by omega),if_neg (by omega),add_zero,if_pos le_rfl,if_neg (by omega),if_pos rfl,if_pos ⟨by omega,by omega⟩,if_neg (by omega),if_neg (by omega),if_pos ⟨by omega,by omega⟩,if_pos ⟨le_rfl,rfl⟩];rw[show mp+1-1=mp by omega]at h0 ⊢;rw[h8,h0];have e1:2*mp-(mp-1)=mp+1:=(by omega);have e2:mp-(mp-1)=1:=(by omega);have e3:mp-1+2=mp+1:=(by omega);have e4:mp-1+1=mp:=(by omega);have e5:G (mp-1)=(mp:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((mp-1:ℕ):ℤ)=(mp:ℤ)-1 by omega)
         rw[e1,e2,e3,e4,e5];push_cast;field_simp;ring
       . by_cases hpm_eq:p=mp
         . subst hpm_eq;have h9:=n (by omega);rw[if_pos le_rfl,if_pos rfl,if_pos le_rfl,if_neg t,if_neg hp1',add_zero,if_neg (by omega),if_pos ⟨le_rfl,by omega⟩,if_neg (by omega),if_pos ⟨le_rfl,rfl⟩,zero_add,a (p+1) (by omega),Int.cast_zero,mul_zero,zero_mul,zero_add,h9,r];simp only[Nat.sub_self,zero_add,Nat.sub_zero];have hp0':(p:Q) ≠ 0:=(by exact_mod_cast (show p ≠ 0 by omega));push_cast;field_simp[hp0'];ring
         . by_cases hpm1:p=mp-1
           . subst hpm1;have s:=q (by omega);have x:=n (by omega);rw[if_pos le_rfl,if_neg hpm_eq,if_pos rfl,if_pos le_rfl,if_neg t,if_neg hp1',add_zero,if_pos ⟨by omega,by omega⟩,if_pos ⟨le_rfl,rfl⟩,if_pos ⟨by omega,by omega⟩,if_neg (by omega),if_neg (by omega)];rw[show mp-1+1=mp by omega]at s ⊢;rw[s,x,r];have e1:2*mp-(mp-1)=mp+1:=(by omega);have e2:mp-(mp-1)=1:=(by omega);have e3:mp-1+2=mp+1:=(by omega);have e4:mp+1-mp=1:=(by omega);have e5:G (mp-1)=(mp:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((mp-1:ℕ):ℤ)=(mp:ℤ)-1 by omega)
             rw[e1,e2,e3,e4,e5,Nat.cast_sub (by omega:1<=mp),Nat.cast_one];push_cast;field_simp;ring
           . rw[if_pos le_rfl,if_neg hpm_eq,if_neg hpm1,add_zero,if_pos le_rfl,if_neg t,if_neg hp1',add_zero,if_pos ⟨by omega,l⟩,if_neg (by omega),if_neg (by omega),if_pos ⟨hpm,by omega⟩,if_neg (by omega),if_neg (by omega),q (by omega),n (by omega),r];field_simp
   . have k:D-p< mp:=(by omega);rw[if_neg hmpD,add_zero]
     by_cases hmD:m<=D
     . rw[if_pos hmD]
       by_cases hpm_eq:p=m
       . subst hpm_eq;have hw':=n k;rw[if_pos rfl,if_neg (by omega),if_pos ⟨le_rfl,k⟩,if_neg (by omega),if_pos ⟨hmD,rfl⟩,a (p+1) (by omega),Int.cast_zero,mul_zero,zero_mul,zero_add,zero_add,hw',r];push_cast;field_simp;ring
       . by_cases hpm1:p=m-1
         . have hu':=q (by omega);have hw':=n k;rw[if_neg hpm_eq,if_pos hpm1,if_pos ⟨by omega,l⟩,if_pos ⟨hmD,hpm1⟩,if_pos ⟨hpm,k⟩,if_neg (by omega),if_neg (by omega)];have y:m=p+1:=(by omega);subst y;rw[show D+1-(p+1)=D-p by omega,hu',hw',r];have e1:2*(p+1)-p=p+2:=(by omega);have e2:p+1-p=1:=(by omega);rw[e1,e2];push_cast;field_simp;ring
         . rw[if_neg hpm_eq,if_neg hpm1,add_zero,if_pos ⟨by omega,l⟩,if_neg (by omega),if_neg (by omega),if_pos ⟨hpm,k⟩,if_neg (by omega),if_neg (by omega),q (by omega),n k,r];field_simp
     . rw[if_neg hmD,add_zero,if_pos ⟨by omega,l⟩,if_neg (by omega),if_neg (by omega),if_pos ⟨hpm,k⟩,if_neg (by omega),if_neg (by omega),q (by omega),n k,r];field_simp
 . rw[a p (by omega),a (p+1) (by omega),Int.cast_zero];have h1:¬ (p< m/\D-p<=mp):=(by omega);have h2:¬ (p<=m/\D-p< mp):=(by omega);rw[if_neg h1,if_neg h2,add_zero,zero_mul,mul_zero,zero_mul,zero_add];have h3:¬ (p=m):=(by omega);have h4:¬ (p=m-1):=(by omega);have h5:¬ (mp<=D):=(by omega);rw[if_neg h5,add_zero];split_ifs<;> first | omega | ring
lemma H7 (u w:ℕ->ℤ)(m mp D:ℕ) (i:4<=D) (j:m<=mp) (k:2*D<=m+mp) (a:2*D<3*m) (d:mp<2*D) (b:∀ p,0<=u p) (e:∀ p,m< p->u p=0) (f:∀ p< m,((p+1:ℕ):ℤ)*((2*m-p:ℕ):ℤ)*u (p+1)= ((p+2:ℕ):ℤ)*((m-p:ℕ):ℤ)*u p) (c:∀ q,0<=w q) (h:∀ q,mp< q->w q=0) (g:∀ q< mp,((q+1:ℕ):ℤ)*((2*mp-q:ℕ):ℤ)*w (q+1)= ((q+2:ℕ):ℤ)*((mp-q:ℕ):ℤ)*w q) : (((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) - 5*((D+2:ℕ):ℤ)^2)*(∑ p∈range (D+1),u p*w (D-p))^2<= ((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)* (∑ p∈range D,u p*w (D-1 - p))* (∑ p∈range (D+2),u p*w (D+1-p)):=by
 set T0:Q:=1-15/G (D+2)^2-5/G (m+mp+7)
 suffices hQ:T0*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2<=(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)) by
  have h8:(0:Q)<G (D+2)^2:=(by positivity);have hn:(0:Q)<G (m+mp+7):=(by positivity);have x:=mul_le_mul_of_nonneg_left hQ (mul_pos h8 hn).le;have h9:G (D+2)^2*G (m+mp+7)*T0=G (D+2)^2*G (m+mp+7)-15*G (m+mp+7) -
   5*G (D+2)^2:=by
   dsimp only[T0];field_simp[h8.ne',hn.ne']
  have hZ:((((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) -
   5*((D+2:ℕ):ℤ)^2:ℤ):Q)*
   ((∑ p∈range (D+1),u p*w (D-p):ℤ):Q)^2<=
   ((((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ):ℤ):Q)*((∑ p∈range D,u p*w (D-1 - p):ℤ):Q)*((∑ p∈range (D+2),u p*w (D+1-p):ℤ):Q):=by
   rw[<- mul_assoc,h9]at x;push_cast at x ⊢;linarith
  exact_mod_cast hZ
 have he:0<=T0:=by
  dsimp only[T0];have h1:15/G (D+2)^2<=15/36:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   have:(6:Q)<=G (D+2):=by exact_mod_cast (show 6<=D+2 by omega)
   nlinarith
  have h2:5/G (m+mp+7)<=5/15:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   have:(15:Q)<=G (m+mp+7):=by exact_mod_cast (show 15<=m+mp+7 by omega)
   nlinarith
  linarith
 have hh:3<=m:=(by omega);let t:ℕ->Q:=fun p=>(u p:Q)*(w (D-p):Q);let al_p:ℕ->Q:=fun p=> if p< m/\D-p<=mp then
  (if m<=D/\p=m-1 then (p:Q)/G (p+1)
   else (if mp<=D/\D-p=mp then (G (p+2))^2/G (p+1) else (G (p+2)))*G (m-p)/G (2*m-p)) else 0
 let n:ℕ->Q:=fun p=> if p<=m/\D-p< mp then
  (if mp<=D/\D-p=mp-1 then (G (D-p))/G (D-p+1)
   else (if m<=D/\p=m then (G (D-p+2))^2/G (D-p+1) else (G (D-p+2)))*G (mp-(D-p))/G (2*mp-(D-p))) else 0
 let be_p:ℕ->Q:=fun p=> if 1<=p/\p<=m/\D-p<=mp then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0;let r:ℕ->Q:=fun p=> if 1<=D-p/\p<=m/\D-p<=mp then
  G (D-p)*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0
 have z:G (D+1)*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))=∑ p∈range (D+1),(al_p p+n p)*t p:=by
  rw[O5]
  have h5:∑ p∈range (D+1),(if m<=D then (if p=m then (u m:Q)*(w (D+1-m):Q)
   else if p=m-1 then -((u m:Q)*(w (D+1-m):Q)) else 0) else 0)=0:=by
   by_cases hmD:m<=D
   . simp only[if_pos hmD];exact Ro (D+1) m (m-1) _ (by omega) (by omega) (by omega)
   . simp[hmD]
  have h6:∑ p∈range (D+1),(if mp<=D then (if p=0 then (u 1:Q)*(w D:Q)
   else if p=1 then -((u 1:Q)*(w D:Q)) else 0) else 0)=0:=by
   by_cases hmpD:mp<=D
   . simp only[if_pos hmpD];exact Ro (D+1) 0 1 _ (by omega) (by omega) (by omega)
   . simp[hmpD]
  have ha:∑ p∈range (D+1),(G (p+1)*(u (p+1):Q)*(w (D-p):Q)+G (D+1-p)*(u p:Q)*(w (D+1-p):Q))=∑ p∈range (D+1),((G (p+1)*(u (p+1):Q)*(w (D-p):Q)+G (D+1-p)*(u p:Q)*(w (D+1-p):Q))+(if m<=D then (if p=m then (u m:Q)*(w (D+1-m):Q)
   else if p=m-1 then -((u m:Q)*(w (D+1-m):Q)) else 0) else 0)+
   (if mp<=D then (if p=0 then (u 1:Q)*(w D:Q)
    else if p=1 then -((u 1:Q)*(w D:Q)) else 0) else 0)):=by
   symm;rw[sum_add_distrib,sum_add_distrib,h5,h6,add_zero,add_zero]
  rw[ha];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;exact Hl u w m mp D p i j k a hp e f h g
 have h0:∑ p∈range (D+1),(be_p p+r p)*t p<=G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)):=by
  rw[Vo];refine sum_le_sum fun p hp=> ?_;rw[mem_range]at hp;dsimp only[be_p,r,t];have l:D-p<=mp:=by omega
  by_cases y:p<=m
  . have hb:(if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0)=(if 1<=p/\p<=m/\D-p<=mp then (p:Q)*G (2*m+1-p)/G (m+1-p) else 0)*((u p:Q)*(w (D-p):Q)):=by
     by_cases hp1:1<=p
     . rw[if_pos hp1,if_pos ⟨hp1,y,l⟩,Ib f hp1 y];field_simp
     . rw[if_neg hp1,if_neg (by omega),zero_mul]
    have hd:(if p< D then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0)=(if 1<=D-p/\p<=m/\D-p<=mp then
     G (D-p)*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0)*
     ((u p:Q)*(w (D-p):Q)):=by
     by_cases hpD:p< D
     . rw[if_pos hpD,if_pos ⟨by omega,y,l⟩,Ib g (p:=D-p) (by omega) l];field_simp
     . rw[if_neg hpD,if_neg (by omega),zero_mul]
    rw[hb,hd];linarith
  . rw[if_neg (by omega),if_neg (by omega),add_zero,zero_mul];have h1:0<=if 1<=p then (G (p+1))*(u (p-1):Q)*(w (D-p):Q) else 0:=by
     split_ifs
     . exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast b _)) (by exact_mod_cast c _)
     . exact le_rfl
    have h2:0<=if p< D then (G (D-p+1))*(u p:Q)*(w (D-p - 1):Q) else 0:=by
     split_ifs
     . exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast b _)) (by exact_mod_cast c _)
     . exact le_rfl
    linarith
 have hf:=Gm (range (D+1)) t (fun p=> al_p p+n p) (fun p=> be_p p+r p)
  (G (D+1)*G (D+3)*T0) (by positivity)
  (fun p _=> mul_nonneg (by exact_mod_cast b _) (by exact_mod_cast c _))
  (fun p _=> by dsimp only[al_p,n];split_ifs<;> positivity)
  (fun p _=> by dsimp only[be_p,r];split_ifs<;> positivity)
  (fun p hp hpos=> by
   rw[mem_range]at hp;have y:p<=m:=by
    by_contra hc;push Not at hc
    have:t p=0:=by simp[t,e p hc]
    linarith
   have h4:D-p<=mp:=(by omega);dsimp only[al_p,n,be_p,r];have e1:(p< m/\D-p<=mp)↔p< m:=(by omega);have e2:(p<=m/\D-p< mp)↔D-p< mp:=(by omega);have e3:(1<=p/\p<=m/\D-p<=mp)↔1<=p:=(by omega);have e4:(1<=D-p/\p<=m/\D-p<=mp)↔1<=D-p:=(by omega);simp only[e1,e2,e3,e4]
   by_cases hw:(D-p)*m<=p*mp
   . exact Hk m mp D p (D-p) i a (by omega) (by omega) d k (by omega) y h4 hw
   . push Not at hw;have s:=Hk mp m D (D-p) p i (by omega) a d (by omega) (by omega)
      (by omega) h4 y (by omega)
     have v:G (mp+m+7)=G (m+mp+7):=by
      exact_mod_cast (show mp+m+7=m+mp+7 by omega)
     dsimp only at s;rw[v]at s;dsimp only[T0];rw[add_comm (if p< m then _ else _),add_comm (if 1<=p then _ else _)]
     exact s)
 have h3:0<=∑ p∈range (D+1),(al_p p+n p)*t p:=sum_nonneg fun p _=> mul_nonneg (by dsimp only[al_p,n];split_ifs<;> positivity)
  (mul_nonneg (by exact_mod_cast b _) (by exact_mod_cast c _))
 have hg:(G (D+1)*G (D+3)*T0)*(∑ p∈range (D+1),t p)^2<=(G (D+1)*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q)))*(G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=by
  calc (G (D+1)*G (D+3)*T0)*(∑ p∈range (D+1),t p)^2
        <=(∑ p∈range (D+1),(al_p p+n p)*t p)*(∑ p∈range (D+1),(be_p p+r p)*t p):=hf
   _<=(∑ p∈range (D+1),(al_p p+n p)*t p)*(G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=mul_le_mul_of_nonneg_left h0 h3
   _=_:=by rw[z]
 have h7:(0:Q)<G (D+1)*G (D+3):=(by positivity);have x:(G (D+1)*G (D+3))*(T0*(∑ p∈range (D+1),t p)^2)<=(G (D+1)*G (D+3))*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=(by linarith);exact le_of_mul_le_mul_left x h7
lemma Ir (m mp D q:ℕ)(al_p be_p B F:Q) (d:4<=D) (c:m<=mp) (e:2*D<=mp) (f:q<=D) (b:0<=al_p) (g:0<=be_p) (h:0<=B) (_hF:0<=F) (a:G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<= (al_p+B/(G (2*mp-q)/G (mp-q)))* (be_p+F*(G (2*mp-q)/G (mp-q)))) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (al_p+B/(G (2*mp-q)/G (mp-q)))* (be_p+F*(G (2*mp+1-q)/G (mp+1-q))):=by
 set i:Q:=G (2*mp-q)/G (mp-q);set k:Q:=G (2*mp+1-q)/G (mp+1-q);have t:(0:Q)<G (mp-q):=by (try dsimp[G]);exact_mod_cast (show 0< mp-q by omega)
 have s:(0:Q)<G (mp+1-q):=by (try dsimp[G]);exact_mod_cast (show 0< mp+1-q by omega)
 have l:(0:Q)<G (2*mp-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*mp-q by omega)
 have j:0< i:=div_pos l t;have n:k/i=1-(mp:Q)/(G (mp+1-q)*G (2*mp-q)):=by
  dsimp only[i,k];have e1:G (mp-q)=G (mp+1-q)-1:=by
   (try dsimp[G]);exact_mod_cast (show ((mp-q:ℕ):ℤ)=((mp+1-q:ℕ):ℤ)-1 by omega)
  have e2:G (2*mp+1-q)=G (2*mp-q)+1:=by
   (try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=((2*mp-q:ℕ):ℤ)+1 by omega)
  have e3:G (2*mp-q)-G (mp+1-q)+1=(mp:Q):=by
   (try dsimp[G]);exact_mod_cast (show ((2*mp-q:ℕ):ℤ)-((mp+1-q:ℕ):ℤ)+1=(mp:ℤ) by omega)
  rw[e1,e2,<- e3];field_simp[t.ne',s.ne',l.ne'];ring
 have z:k/i<=1:=by
  rw[n];linarith [show (0:Q)<=(mp:Q)/(G (mp+1-q)*G (2*mp-q)) by positivity]
 have h0:(mp:Q)/(G (mp+1-q)*G (2*mp-q))<=5/G (m+mp+7):=by
  rw[div_le_div_iff₀ (mul_pos s l) (by positivity)];have h1:mp+2<=2*(mp+1-q):=(by omega);have h2:3*mp<=2*(2*mp-q):=(by omega);have h3:m+mp+7<=2*mp+7:=(by omega);have h4:4*mp*(m+mp+7)<=20*((mp+1-q)*(2*mp-q)):=(by nlinarith);have hQ:G (4*mp*(m+mp+7))<=G (20*((mp+1-q)*(2*mp-q))):=by
   (try dsimp[G]);exact_mod_cast h4
  push_cast at hQ ⊢;linarith
 have p:1-5/G (m+mp+7)<=k/i:=(by linarith);have r:0<=k/i:=div_nonneg (by positivity) j.le;have v:(k/i)*(be_p+F*i)<=be_p+F*k:=by
  have h1:(k/i)*be_p<=be_p:=(by nlinarith);have h2:(k/i)*(F*i)=F*k:=(by field_simp[j.ne']);linarith
 have w:0<=al_p+B/i:=add_nonneg b (div_nonneg h j.le);have h5:(k/i)*((al_p+B/i)*(be_p+F*i))<=(al_p+B/i)*(be_p+F*k):=by
  have:=mul_le_mul_of_nonneg_left v w
  linarith [show (k/i)*((al_p+B/i)*(be_p+F*i))=(al_p+B/i)*((k/i)*(be_p+F*i)) by ring]
 have h6:(k/i)*(G (D+1)^3*G (D+3)*(1-15/G (D+2)^2))<=(k/i)*((al_p+B/i)*(be_p+F*i)):=mul_le_mul_of_nonneg_left a r;have x:0<=1-15/G (D+2)^2:=by
  have h8:(6:Q)<=G (D+2):=(by exact_mod_cast (show 6<=D+2 by omega));rw[sub_nonneg,div_le_one (by positivity)];nlinarith
 have y:1-15/G (D+2)^2-5/G (m+mp+7)<=(k/i)*(1-15/G (D+2)^2):=by
  have h1:(1-5/G (m+mp+7))*(1-15/G (D+2)^2)<=(k/i)*(1-15/G (D+2)^2):=mul_le_mul_of_nonneg_right p x;have h2:0<=(5/G (m+mp+7))*(15/G (D+2)^2):=(by positivity);linarith [show (1-5/G (m+mp+7))*(1-15/G (D+2)^2)=1-15/G (D+2)^2-5/G (m+mp+7)+(5/G (m+mp+7))*(15/G (D+2)^2) by ring]
 have u:0<=G (D+1)^3*G (D+3):=(by positivity);have h7:=mul_le_mul_of_nonneg_left y u;linarith [show (G (D+1))^3*G (D+3)*((k/i)*(1-15/G (D+2)^2))=(k/i)*(G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)) by ring]
lemma Gn {al_p be_p B F b a:Q} (e:0<=al_p) (g:0<=F) (c:0< b) (d:b<=a) (f:al_p*F*a^2<=B*be_p) : (al_p+B/a)*(be_p+F*a)<=(al_p+B/b)*(be_p+F*b):=by
 have h:0< a:=lt_of_lt_of_le c d;have k:(al_p+B/b)*(be_p+F*b)-(al_p+B/a)*(be_p+F*a)=(a-b)*(B*be_p-al_p*F*b*a)/(b*a):=by
  field_simp[c.ne',h.ne'];ring
 have l:al_p*F*b*a<=al_p*F*a^2:=by
  have i:0<=al_p*F*a:=mul_nonneg (mul_nonneg e g) h.le
  have:=mul_le_mul_of_nonneg_left d i
  linarith [show al_p*F*a*b=al_p*F*b*a by ring,show al_p*F*a*a=al_p*F*a^2 by ring]
 have j:0<=(a-b)*(B*be_p-al_p*F*b*a):=mul_nonneg (by linarith) (by linarith);have i:0<=(a-b)*(B*be_p-al_p*F*b*a)/(b*a):=div_nonneg j (mul_pos c h).le;linarith
lemma Vp {a b c d f e:Q} (g:0<=a) (i:0<=b) (h:0<=c) (j:0<=d) (k:0<=f) (l:0<=e) (m:f^2<=a*c) (n:e^2<=b*d) : (f+e)^2<=(a+b)*(c+d):=by
 have p:(2*f*e)^2<=(a*d+b*c)^2:=by
  have t:f^2*e^2<=(a*c)*(b*d):=mul_le_mul m n (sq_nonneg e) (mul_nonneg g h);have u:0<=(a*d-b*c)^2:=sq_nonneg _;linarith [show (a*d+b*c)^2-(2*f*e)^2=(a*d-b*c)^2+4*((a*c)*(b*d)-f^2*e^2) by ring]
 have s:2*f*e<=a*d+b*c:=by
  have q:0<=2*f*e:=(by positivity);have r:0<=a*d+b*c:=add_nonneg (mul_nonneg g j) (mul_nonneg i h);nlinarith only[p,q,r]
 linarith [show (a+b)*(c+d)-(f+e)^2=(a*c-f^2)+(b*d-e^2)+(a*d+b*c-2*f*e) by ring]
lemma Hm (p s:ℕ)(a:2<=p)(b:2<=s) :
 let P:Q:=(p:Q)^2+(p:Q)-1
 let e:Q:=((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))
 let W1:Q:=P-14/25*(P*e+1/P)
 0<=W1/\W1^2<=(G (p+1)*G (p+2)*(s:Q)/G (p+2*s))*((p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)):=by
 intro P e W1;have i:(2:Q)<=(p:Q):=by (try dsimp[G]);exact_mod_cast a
 have k:(2:Q)<=(s:Q):=(by exact_mod_cast b);have m:(5:Q)<=P:=by dsimp only[P];nlinarith only[i]
 have c:0< P:=(by linarith);have d:(0:Q)<(s:Q)+1:=(by positivity);have f:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have j:0<=e:=by dsimp only[e];positivity
 have n:e<=1/3:=by
  dsimp only[e];rw[div_le_div_iff₀ (mul_pos d f) (by norm_num)];nlinarith only[i,k]
 have q:1/P^2<=1/25:=by
  rw[div_le_div_iff₀ (sq_pos_of_pos c) (by norm_num)];nlinarith only[m]
 have g :
  (G (p+1)*G (p+2)*(s:Q)/G (p+2*s))*
  ((p:Q)*G (p-1)*G (p+2*s+1)/G (s+1))=
  (P^2-1)*(1-e):=by
  have r:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
  rw[r];dsimp only[P,e];push_cast;field_simp[d.ne',f.ne'];ring
 have h:0<=W1:=by
  dsimp only[W1];have v:P*e+1/P=P*(e+1/P^2):=(by field_simp[c.ne']);rw[v];have w:e+1/P^2<=28/75:=(by linarith);nlinarith only[c,w]
 refine ⟨h,?_⟩;rw[g];have t:(P^2-1)*(1-e)-W1^2=e+(P^2*e+1)*(3/25-196/625*(e+1/P^2)):=by
  dsimp only[W1];field_simp[c.ne'];ring
 have u:0<=3/25-196/625*(e+1/P^2):=(by linarith);have l:0<=P^2*e+1:=(by positivity);have x:0<=e+(P^2*e+1)*(3/25-196/625*(e+1/P^2)):=add_nonneg j (mul_nonneg l u);linarith
lemma Hn (p q D:ℕ)(a:2<=p)(b:1<=q)(c:p+q=D) :
 let X:Q:=G (D+p+2)
 let Y:Q:=G (q+1)
 let W2:Q:=X*Y-11/20*(X/Y+Y/X)
 0<=W2/\W2<=X*Y/\W2^2<=(G (D+p+1)*G (q+2))*((q:Q)*G (D+p+3)):=by
 intro X Y W2;have j:(2:Q)<=X:=by dsimp only[X];exact_mod_cast (show 2<=D+p+2 by omega)
 have m:(2:Q)<=Y:=by dsimp only[Y];exact_mod_cast (show 2<=q+1 by omega)
 have d:0< X:=(by linarith);have e:0< Y:=(by linarith);have h:0<=W2:=by
  dsimp only[W2];have x:X*Y-11/20*(X/Y+Y/X)=(20*X^2*Y^2-11*X^2-11*Y^2)/(20*X*Y):=by
   field_simp[d.ne',e.ne'];ring
  rw[x];refine div_nonneg ?_ (by positivity);have s:4<=X^2:=(by nlinarith only[j]);have t:4<=Y^2:=(by nlinarith only[m]);nlinarith only[s,t]
 have g:W2<=X*Y:=by
  dsimp only[W2];linarith [show (0:Q)<=11/20*(X/Y+Y/X) by positivity]
 have i:(G (D+p+1)*G (q+2))*((q:Q)*G (D+p+3))=(X^2-1)*(Y^2-1):=by
  dsimp only[X,Y];push_cast;ring
 have k:(X-11/(20*X))^2<=X^2-1:=by
  have n:(X^2-1)-(X-11/(20*X))^2=(40*X^2-121)/(400*X^2):=by
   field_simp[d.ne'];ring
  have r:0<=(40*X^2-121)/(400*X^2):=div_nonneg (by nlinarith only[j]) (by positivity);linarith
 have l:(Y-11/(20*Y))^2<=Y^2-1:=by
  have n:(Y^2-1)-(Y-11/(20*Y))^2=(40*Y^2-121)/(400*Y^2):=by
   field_simp[e.ne'];ring
  have r:0<=(40*Y^2-121)/(400*Y^2):=div_nonneg (by nlinarith only[m]) (by positivity);linarith
 have f:W2<=(X-11/(20*X))*(Y-11/(20*Y)):=by
  dsimp only[W2];have n:(X-11/(20*X))*(Y-11/(20*Y))-(X*Y-11/20*(X/Y+Y/X))=121/(400*X*Y):=by
   field_simp[d.ne',e.ne'];ring
  have r:0<=121/(400*X*Y):=(by positivity);linarith
 refine ⟨h,g,?_⟩;rw[i];have u:W2^2<=((X-11/(20*X))*(Y-11/(20*Y)))^2:=by
  nlinarith only[h,f]
 have v:((X-11/(20*X))*(Y-11/(20*Y)))^2=(X-11/(20*X))^2*(Y-11/(20*Y))^2:=(by ring);have w:(X-11/(20*X))^2*(Y-11/(20*Y))^2<=(X^2-1)*(Y^2-1):=mul_le_mul k l (sq_nonneg _) (by nlinarith only[j]);linarith
lemma U7 (D n:ℕ)(a:4<=D)(b:1<=n) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/(n:Q))<= (G (D+1)*G (D+2)* (1-8/G (D+2)^2-5/(2*(n:Q))))^2:=by
 have e:(0:Q)<G (D+2):=(by positivity);have g:(0:Q)<(n:Q):=(by exact_mod_cast (show 0< n by omega));have f :
  (G (D+1)*G (D+2)*(1-8/G (D+2)^2-5/(2*(n:Q))))^2 -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2-5/(n:Q))=
  G (D+1)^2*(49/G (D+2)^2+35/(n:Q)+25*G (D+2)^2/(4*(n:Q)^2)):=by
  have c:G (D+1)*G (D+3)=G (D+2)^2-1:=by push_cast;ring
  have d:G (D+1)^3*G (D+3)=G (D+1)^2*(G (D+2)^2-1):=by
   rw[show (G (D+1))^3*G (D+3)=G (D+1)^2*(G (D+1)*G (D+3)) by ring,c]
  rw[d];field_simp[e.ne',g.ne'];ring
 have h:0<=G (D+1)^2*(49/G (D+2)^2+35/(n:Q)+25*G (D+2)^2/(4*(n:Q)^2)):=by
  positivity
 linarith
lemma Rw (D:ℕ) : G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<= (G (D+1)*G (D+2)*(1-8/G (D+2)^2))^2:=by
 have c:(0:Q)<G (D+2):=(by positivity);have d :
  (G (D+1)*G (D+2)*(1-8/G (D+2)^2))^2 -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  49*G (D+1)^2/G (D+2)^2:=by
  have a:G (D+1)*G (D+3)=G (D+2)^2-1:=by push_cast;ring
  have b:G (D+1)^3*G (D+3)=G (D+1)^2*(G (D+2)^2-1):=by
   rw[show (G (D+1))^3*G (D+3)=G (D+1)^2*(G (D+1)*G (D+3)) by ring,a]
  rw[b];field_simp[c.ne'];ring
 have e:0<=49*G (D+1)^2/G (D+2)^2:=(by positivity);linarith
lemma Yl (m mp D:ℕ)(a:4<=D)(b:D<=m)(c:2*D<=mp) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= ((if D< m then (G (D+1))*G (D+2)*G (m-D)/G (2*m-D) else 0)+ G (2*D+1)*2*(mp:Q)/G (2*mp))* ((D:Q)*G (D-1)*G (2*m+1-D)/G (m+1-D)):=by
 set s:ℕ:=m-D;have e:G (D+1)^3*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=G (D+1)^3*G (D+3)*(1-15/G (D+2)^2):=mul_le_mul_of_nonneg_left (by linarith [show (0:Q)<=5/G (m+mp+7) by positivity]) (by positivity);have i:(if D< m then (G (D+1))*G (D+2)*G (m-D)/G (2*m-D) else 0)=G (D+1)*G (D+2)*(s:Q)/G (D+2*s):=by
  by_cases hlt:D< m
  . rw[if_pos hlt,show 2*m-D=D+2*s by omega]
  . rw[if_neg hlt,show s=0 by omega];simp
 have j:G (2*D+1)*2*(mp:Q)/G (2*mp)=G (2*D+1):=by
  have g:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));push_cast;field_simp[g]
 have k:(D:Q)*G (D-1)*G (2*m+1-D)/G (m+1-D)=(D:Q)*G (D-1)*G (D+2*s+1)/G (s+1):=by
  rw[show 2*m+1-D=D+2*s+1 by omega,show m+1-D=s+1 by omega]
 rw[i,j,k];refine le_trans e ?_;have l:(0:Q)<G (D+2*s):=(by positivity);have n:(0:Q)<G (s+1):=(by positivity);have p:(0:Q)<G (D+2)^2:=(by positivity);have h:(G (D+1)*G (D+2)*(s:Q)/G (D+2*s)+G (2*D+1))*((D:Q)*G (D-1)*G (D+2*s+1)/G (s+1)) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  ((G (D+1)*G (D+2)*(s:Q)+G (2*D+1)*G (D+2*s))*(D:Q)*G (D-1)*G (D+2*s+1)*G (D+2)^2 -
   G (D+1)^3*G (D+3)*(G (D+2)^2-15)*
   G (D+2*s)*G (s+1)) /
  (G (D+2*s)*G (s+1)*G (D+2)^2):=by
  field_simp[l.ne',n.ne',p.ne']
 rw[<- sub_nonneg,h];refine div_nonneg ?_ (by positivity);have f:=Km ((D-4:ℕ):ℤ) (s:ℤ) (by omega) (by omega);have d:=R f;have r:(D:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
 have q:G (D-1)=G (D-4)+3:=by (try dsimp[G]);exact_mod_cast (show ((D-1:ℕ):ℤ)=((D-4:ℕ):ℤ)+3 by omega)
 push_cast;rw[r,q];exact O d (by push_cast;ring)
lemma Ym (m mp D q:ℕ) (b:4<=D) (c:2*D<3*m) (a:m<=mp) (d:2*D<=mp) (e:m+q=D) (f:1<=q) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (D+m+1)*G (q+2)*G (mp-q)/G (2*mp-q))* ((m:Q)*G (m-1)*G (2*m+1-m)/G (m+1-m)+ (q:Q)*G (D+m+3)*G (2*mp+1-q)/G (mp+1-q)):=by
 have ha:3<=m:=by omega
 by_cases h43:m=3/\q=1
 . rcases h43 with ⟨rfl,rfl⟩
   have hD:D=4:=(by omega);subst hD;have r:8<=mp:=(by omega);have s:(mp:Q) ≠ 0:=(by exact_mod_cast (show mp ≠ 0 by omega));have h4:(0:Q)<G (2*mp-1):=by (try dsimp[G]);exact_mod_cast (show 0<2*mp-1 by omega)
   have h5:(0:Q)<G (3+mp+7):=(by positivity);have t:G (2*mp+1-1)/G (mp+1-1)=2:=by
    rw[show 2*mp+1-1=2*mp by omega,show mp+1-1=mp by omega];push_cast;field_simp[s]
   have g:(G (4+3+1)*G (1+2)*G (mp-1)/G (2*mp-1))*(G (3)*G (3-1)*G (2*3+1-3)/G (3+1-3)+G (1)*G (4+3+3)*G (2*mp+1-1)/G (mp+1-1))=1056*((mp:Q)-1)/(2*(mp:Q)-1):=by
    have e1:G (mp-1)=(mp:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((mp-1:ℕ):ℤ)=(mp:ℤ)-1 by omega)
    have e2:G (2*mp-1)=2*(mp:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((2*mp-1:ℕ):ℤ)=2*(mp:ℤ)-1 by omega)
    have h6:(G (1)*G (4+3+3)*G (2*mp+1-1)/G (mp+1-1))=20:=by
     rw[mul_div_assoc,t];norm_num
    rw[h6,e1,e2];norm_num;ring
   have n:G (4+1)^3*G (4+3)*(1-15/G (4+2)^2-5/G (3+mp+7))=875*(21*((mp:Q)+10)-180)/(36*((mp:Q)+10)):=by
    have e3:G (3+mp+7)=(mp:Q)+10:=by push_cast;ring
    rw[e3];norm_num;field_simp[show (mp:Q)+10 ≠ 0 by positivity];ring
   have k:(8:Q)<=(mp:Q):=(by exact_mod_cast r);rw[g,n];rw[div_le_div_iff₀ (by positivity) (by linarith only[k])];nlinarith only[k]
 ·
  have g:(G (D+m+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((m:Q)*G (m-1)*G (2*m+1-m)/G (m+1-m)+(q:Q)*G (D+m+3)*G (2*mp+1-q)/G (mp+1-q))=(0+(G (D+m+1)*G (q+2))/(G (2*mp-q)/G (mp-q)))*((m:Q)*G (m-1)*G (m+1)+((q:Q)*G (D+m+3))*(G (2*mp+1-q)/G (mp+1-q))):=by
   rw[show 2*m+1-m=m+1 by omega,show m+1-m=1 by omega];have h1:G (mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp-q ≠ 0 by omega)
   have h2:G (2*mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-q ≠ 0 by omega)
   have h3:G (mp+1-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-q ≠ 0 by omega)
   push_cast;field_simp[h1,h2,h3];ring
  rw[g];refine Ir m mp D q 0 ((m:Q)*G (m-1)*G (m+1))
   (G (D+m+1)*G (q+2)) ((q:Q)*G (D+m+3))
   b a d (by omega) le_rfl (by positivity) (by positivity) (by positivity) ?_
  set Xq:Q:=G (2*mp-q)/G (mp-q);set u:Q:=G (4*D-q)/G (2*D-q);have l:0< Xq:=div_pos (by exact_mod_cast (show 0<2*mp-q by omega))
   (by exact_mod_cast (show 0< mp-q by omega))
  have i:Xq<=u:=by
   dsimp only[Xq,u]
   rw[div_le_div_iff₀ (by exact_mod_cast (show 0< mp-q by omega))
    (by exact_mod_cast (show 0<2*D-q by omega))]
   have h1:2*mp-q=2*(mp-q)+q:=(by omega);have h2:4*D-q=2*(2*D-q)+q:=(by omega);have h3:2*D-q<=mp-q:=(by omega);have v:(2*mp-q)*(2*D-q)<=(4*D-q)*(mp-q):=by rw[h1,h2];nlinarith
   exact_mod_cast v
  have p:=Gn (al_p:=0) (be_p:=(m:Q)*G (m-1)*G (m+1))
   (B:=G (D+m+1)*G (q+2)) (F:=(q:Q)*G (D+m+3))
   le_rfl (by positivity) l i (by simp;positivity)
  refine le_trans ?_ p;have w:(0:Q)<G (4*D-q):=by (try dsimp[G]);exact_mod_cast (show 0<4*D-q by omega)
  have x:(0:Q)<G (2*D-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*D-q by omega)
  have h7:(0:Q)<G (D+2)^2:=(by positivity);have y:(0+G (D+m+1)*G (q+2)/u)*((m:Q)*G (m-1)*G (m+1)+(q:Q)*G (D+m+3)*u) -
   G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
   (G (D+m+1)*G (q+2)*((m:Q)*G (m-1)*G (m+1)*G (2*D-q)+(q:Q)*G (D+m+3)*G (4*D-q))*G (D+2)^2 -
    G (D+1)^3*G (D+3)*(G (D+2)^2-15)*G (4*D-q)) /
   (G (4*D-q)*G (D+2)^2):=by
   dsimp only[u];field_simp[w.ne',x.ne',h7.ne'];ring
  rw[<- sub_nonneg,y];refine div_nonneg ?_ (by positivity);have z:G (2*D-q)=2*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*D-q:ℕ):ℤ)=2*(D:ℤ)-(q:ℤ) by omega)
  have h0:G (4*D-q)=4*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((4*D-q:ℕ):ℤ)=4*(D:ℤ)-(q:ℤ) by omega)
  have h8:G (m-1)=(m:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
  rw[z,h0,h8]
  by_cases hq1':q=1
  . have j:=Ux ((m-4:ℕ):ℤ) (by omega);have h:=R j;have em:(m:Q)=G (m-4)+4:=by (try dsimp[G]);exact_mod_cast (show (m:ℤ)=((m-4:ℕ):ℤ)+4 by omega)
    have eD:(D:Q)=G (m-4)+5:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((m-4:ℕ):ℤ)+5 by omega)
    push_cast;rw[hq1',em,eD];exact O h (by push_cast;ring)
  . have j:=Uy ((q-2:ℕ):ℤ) ((m-2*q-1:ℕ):ℤ) (by omega) (by omega);have h:=R j;have h9:(q:Q)=G (q-2)+2:=by (try dsimp[G]);exact_mod_cast (show (q:ℤ)=((q-2:ℕ):ℤ)+2 by omega)
    have em:(m:Q)=2*G (q-2)+G (m-2*q-1)+5:=by
     (try dsimp[G]);exact_mod_cast (show (m:ℤ)=2*((q-2:ℕ):ℤ)+((m-2*q-1:ℕ):ℤ)+5 by omega)
    have eD:(D:Q)=3*G (q-2)+G (m-2*q-1)+7:=by
     (try dsimp[G]);exact_mod_cast (show (D:ℤ)=3*((q-2:ℕ):ℤ)+((m-2*q-1:ℕ):ℤ)+7 by omega)
    push_cast;rw[h9,em,eD];exact O h (by push_cast;ring)
lemma Yn (m mp D:ℕ)(b:4<=D)(c:2*D<3*m)(a:m<=mp)(d:2*D<=mp) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (2*(m:Q)/G (2*m)+ G (D+1)*G (D+2)*G (mp-D)/G (2*mp-D))* ((D:Q)*G (D+3)*G (2*mp+1-D)/G (mp+1-D)):=by
 have p:(m:Q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show m ≠ 0 by omega)
 have r:2*(m:Q)/G (2*m)=1:=by push_cast;field_simp[p]
 have k:(2*(m:Q)/G (2*m)+G (D+1)*G (D+2)*G (mp-D)/G (2*mp-D))*((D:Q)*G (D+3)*G (2*mp+1-D)/G (mp+1-D))=(1+(G (D+1)*G (D+2))/(G (2*mp-D)/G (mp-D)))*(0+((D:Q)*G (D+3))*(G (2*mp+1-D)/G (mp+1-D))):=by
  rw[r,zero_add];have s:G (mp-D) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp-D ≠ 0 by omega)
  have t:G (2*mp-D) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-D ≠ 0 by omega)
  have u:G (mp+1-D) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-D ≠ 0 by omega)
  field_simp[s,t,u]
 rw[k];refine Ir m mp D D 1 0 (G (D+1)*G (D+2)) ((D:Q)*G (D+3))
  b a d le_rfl (by norm_num) le_rfl (by positivity) (by positivity) ?_
 set h:Q:=G (2*mp-D)/G (mp-D);have l:2<=h:=by
  dsimp only[h];rw[le_div_iff₀ (by exact_mod_cast (show 0< mp-D by omega))];exact_mod_cast (show 2*(mp-D)<=2*mp-D by omega)
 have f:0< h:=(by linarith);have e:(D:Q)*G (D+3)*(((D:Q)^2+3*(D:Q)+4))<=(1+G (D+1)*G (D+2)/h)*(0+(D:Q)*G (D+3)*h):=by
  have q:(1+G (D+1)*G (D+2)/h)*(0+(D:Q)*G (D+3)*h)=(D:Q)*G (D+3)*(h+G (D+1)*G (D+2)):=by
   field_simp[f.ne'];ring
  rw[q];refine mul_le_mul_of_nonneg_left ?_ (by positivity);push_cast;linarith
 refine le_trans ?_ e;have n:(0:Q)<G (D+2)^2:=(by positivity);have i:(D:Q)*G (D+3)*((D:Q)^2+3*(D:Q)+4) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  G (D+3)*((D:Q)*((D:Q)^2+3*(D:Q)+4)*G (D+2)^2 -
   G (D+1)^3*(G (D+2)^2-15))/G (D+2)^2:=by
  field_simp[n.ne']
 rw[<- sub_nonneg,i];refine div_nonneg (mul_nonneg (by positivity) ?_) n.le;have j:=Kn ((D-4:ℕ):ℤ) (by omega);have g:=R j;have v:(D:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
 push_cast;rw[v];exact O g (by push_cast;ring)
lemma Yo (m mp D:ℕ)(b:4<=D)(c:2*D<3*m)(a:m<=mp)(d:2*D<=mp) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (6*G (m-1)/G (2*m-1)+ G (D+2)*G (D+1)*G (mp-(D-1))/G (2*mp-(D-1)))* (G (D-1)*G (D+4)*G (2*mp+1-(D-1))/G (mp+1-(D-1))):=by
 have t:3<=m:=(by omega);have n:(6*G (m-1)/G (2*m-1)+G (D+2)*G (D+1)*G (mp-(D-1))/G (2*mp-(D-1)))*(G (D-1)*G (D+4)*G (2*mp+1-(D-1))/G (mp+1-(D-1)))=(6*G (m-1)/G (2*m-1)+(G (D+2)*G (D+1))/(G (2*mp-(D-1))/G (mp-(D-1))))*(0+(G (D-1)*G (D+4))*(G (2*mp+1-(D-1))/G (mp+1-(D-1)))):=by
  rw[zero_add];have u:G (mp-(D-1)) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp-(D-1) ≠ 0 by omega)
  have v:G (2*mp-(D-1)) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-(D-1) ≠ 0 by omega)
  have w:G (mp+1-(D-1)) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-(D-1) ≠ 0 by omega)
  field_simp[u,v,w]
 rw[n];refine Ir m mp D (D-1) (6*G (m-1)/G (2*m-1)) 0
  (G (D+2)*G (D+1)) (G (D-1)*G (D+4))
  b a d (by omega) (by positivity) le_rfl (by positivity) (by positivity) ?_
 set h:Q:=G (2*mp-(D-1))/G (mp-(D-1));have f:2<=h:=by
  dsimp only[h];rw[le_div_iff₀ (by exact_mod_cast (show 0< mp-(D-1) by omega))];exact_mod_cast (show 2*(mp-(D-1))<=2*mp-(D-1) by omega)
 have g:0< h:=(by linarith);have i:12/5<=6*G (m-1)/G (2*m-1):=by
  rw[div_le_div_iff₀ (by norm_num) (by (try dsimp[G]);exact_mod_cast (show 0<2*m-1 by omega))];have p:12*(2*m-1)<=6*(m-1)*5:=(by omega);have x:G (12*(2*m-1))<=G (6*(m-1)*5):=by (try dsimp[G]);exact_mod_cast p
  push_cast at x ⊢;linarith
 have e:G (D-1)*G (D+4)*(5*G (D+1)*G (D+2)+24)/5<=(6*G (m-1)/G (2*m-1)+G (D+2)*G (D+1)/h)*(0+G (D-1)*G (D+4)*h):=by
  have q:(6*G (m-1)/G (2*m-1)+G (D+2)*G (D+1)/h)*(0+G (D-1)*G (D+4)*h)=G (D-1)*G (D+4)*(6*G (m-1)/G (2*m-1)*h+G (D+2)*G (D+1)):=by
   field_simp[g.ne'];ring
  rw[q];have h1:24/5<=6*G (m-1)/G (2*m-1)*h:=(by nlinarith only[i,f]);have y:(5*G (D+1)*G (D+2)+24)/5<=6*G (m-1)/G (2*m-1)*h+G (D+2)*G (D+1):=(by linarith);have h3:=mul_le_mul_of_nonneg_left y (by positivity:(0:Q)<=G (D-1)*G (D+4));linarith [show (G (D-1))*G (D+4)*((5*G (D+1)*G (D+2)+24)/5)=G (D-1)*G (D+4)*(5*G (D+1)*G (D+2)+24)/5 by ring]
 refine le_trans ?_ e;have r:(0:Q)<G (D+2)^2:=(by positivity);have k:G (D-1)*G (D+4)*(5*G (D+1)*G (D+2)+24)/5 -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  (G (D-1)*G (D+4)*(5*G (D+1)*G (D+2)+24)*G (D+2)^2 -
   5*G (D+1)^3*G (D+3)*(G (D+2)^2-15))/(5*G (D+2)^2):=by
  field_simp[r.ne']
 rw[<- sub_nonneg,k];refine div_nonneg ?_ (by positivity);have l:=Ko ((D-4:ℕ):ℤ) (by omega);have j:=R l;have z:(D:Q)=G (D-4)+4:=by (try dsimp[G]);exact_mod_cast (show (D:ℤ)=((D-4:ℕ):ℤ)+4 by omega)
 have s:G (D-1)=G (D-4)+3:=by (try dsimp[G]);exact_mod_cast (show ((D-1:ℕ):ℤ)=((D-4:ℕ):ℤ)+3 by omega)
 push_cast;rw[z,s];exact O j (by push_cast;ring)
lemma Sh (m mp D p q:ℕ) (c:2*D<3*m) (b:m<=mp) (d:2*D<=mp) (f:p+q=D) (g:2<=p) (i:1<=q) (j:1<=m-p) (a:p*mp<=2*q*m) :
 let s:ℕ:=m-p
 let P:Q:=(p:Q)^2+(p:Q)-1
 let e:Q:=((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)))
 14/25*(P*e)<=5/2+3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
 intro s P e;have t:m=p+s:=(by omega);have hm:p<=2*q:=(by nlinarith only[b,a,g,t]);have hd:p^2<=q*s:=by nlinarith only[d,f,a,t]
 by_cases h2q3p:2*q<=3*p
 ·
  set p0:ℕ:=p-2;set u:ℕ:=2*q-p;set v:ℕ:=3*p-2*q;set r:ℕ:=2*q*s-2*p^2;have h7:=U3 (p0:ℤ) (r:ℤ) (u:ℤ) (v:ℤ)
   (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5:=R h7;set k:Q:=((p:Q)+2*(q:Q))*((p:Q)*(2*(q:Q))+2*(q:Q)*(s:Q))+7*(p:Q)*(2*(q:Q));have h8:(p:Q)*(2*(q:Q))*G (m+mp+7)<=k:=by
   have ha:p*(2*q)*(m+mp+7)<=(p+2*q)*(p*(2*q)+2*q*s)+7*p*(2*q):=by
    have h1:p*mp<=2*q*(p+s):=(by rwa[<- t]);have h2:p*(m+mp+7)<=(p+2*q)*(p+s)+7*p:=(by nlinarith only[h1,t]);nlinarith only[h2]
   have hQ:G (p*(2*q)*(m+mp+7))<=G ((p+2*q)*(p*(2*q)+2*q*s)+7*p*(2*q)):=(by exact_mod_cast ha);dsimp only[k];push_cast at hQ ⊢;linarith only[hQ]
  have x:0< k:=by dsimp only[k];positivity
  have h6:(p:Q)*(2*(q:Q))/k<=1/G (m+mp+7):=by
   rw[div_le_div_iff₀ x (by positivity)];linarith only[h8]
  have y:3/4*(G (D+1)*G (D+2)*((p:Q)*(2*(q:Q))/k))<=3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
   have h1:=mul_le_mul_of_nonneg_left h6 (by positivity:0<=3/4*(G (D+1)*G (D+2)));linarith only[h1,show 3/4*(G (D+1)*G (D+2))*(1/G (m+mp+7))=3/4*(G (D+1)*G (D+2)/G (m+mp+7)) by ring,show 3/4*(G (D+1)*G (D+2))*((p:Q)*(2*(q:Q))/k)=3/4*(G (D+1)*G (D+2)*((p:Q)*(2*(q:Q))/k)) by ring]
  have h9:5/2+3/4*(G (D+1)*G (D+2)*((p:Q)*(2*(q:Q))/k))<=5/2+3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
   linarith only[y]
  refine le_trans ?_ h9;have h0:(0:Q)<(s:Q)+1:=(by positivity);have h3:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have hb:(0:Q)<(2*(p0:Q)+4)^5:=(by positivity);have n:(0:Q)<400*k*(2*(q:Q)*(s:Q)+2*(q:Q))*((p:Q)*(2*(q:Q))+2*(2*(q:Q)*(s:Q))):=by
   positivity
  have hc:(5/2+3/4*(G (D+1)*G (D+2)*((p:Q)*(2*(q:Q))/k))) -
   14/25*(P*e)=
   ((1000*k+75*(p:Q)*(2*(q:Q))*(2*(D:Q)+2)*(2*(D:Q)+4))*(2*(q:Q)*(s:Q)+2*(q:Q))*((p:Q)*(2*(q:Q))+2*(2*(q:Q)*(s:Q))) -
    224*P*(2*(q:Q))*((p:Q)*(2*(q:Q))+2*(q:Q)*(s:Q))*k) /
   (400*k*(2*(q:Q)*(s:Q)+2*(q:Q))*((p:Q)*(2*(q:Q))+2*(2*(q:Q)*(s:Q)))):=by
   dsimp only[e];have h1:(2*(q:Q)*(s:Q)+2*(q:Q)) ≠ 0:=(by positivity);have h2:((p:Q)*(2*(q:Q))+2*(2*(q:Q)*(s:Q))) ≠ 0:=(by positivity);push_cast;field_simp[x.ne',h0.ne',h3.ne',h1,h2];ring
  rw[<- sub_nonneg,hc];refine div_nonneg ?_ n.le;refine nonneg_of_mul_nonneg_right ?_ hb;have ep:(p:Q)=(p0:Q)+2:=(by exact_mod_cast (show (p:ℤ)=(p0:ℤ)+2 by omega));have he:2*(q:Q)=(p:Q)+(u:Q):=(by exact_mod_cast (show 2*(q:ℤ)=(p:ℤ)+(u:ℤ) by omega));have hf:2*(D:Q)=2*(p:Q)+2*(q:Q):=(by exact_mod_cast (show 2*(D:ℤ)=2*(p:ℤ)+2*(q:ℤ) by omega));have hh:2*q*s=2*p^2+r:=by
   have hi:2*p^2<=2*q*s:=(by nlinarith only[hd]);exact (Nat.add_sub_of_le hi).symm
  have hg:2*(q:Q)*(s:Q)=2*(p:Q)^2+(r:Q):=by
   have h:=congrArg (fun z:ℕ=>(z:Q)) hh;push_cast at h;linarith only[h]
  dsimp only[P,k];rw[hf,hg,he,ep];exact O h5 (by push_cast;ring)
 ·
  push Not at h2q3p;set p0:ℕ:=p-2;set w:ℕ:=2*q-3*p;set r:ℕ:=3*s-(2*p+w);have h7:=U0 (p0:ℤ) (w:ℤ) (r:ℤ) (by omega) (by omega) (by omega);have h5:=R h7;set l:Q:=((p:Q)+2*(q:Q))*(3*(m:Q))+21*(p:Q);have h8:3*(p:Q)*G (m+mp+7)<=l:=by
   have ha:3*p*(m+mp+7)<=(p+2*q)*(3*m)+21*p:=(by nlinarith only[a]);have hQ:G (3*p*(m+mp+7))<=G ((p+2*q)*(3*m)+21*p):=(by exact_mod_cast ha);dsimp only[l];push_cast at hQ ⊢;linarith only[hQ]
  have h4:0< l:=by dsimp only[l];positivity
  have h6:3*(p:Q)/l<=1/G (m+mp+7):=by
   rw[div_le_div_iff₀ h4 (by positivity)];linarith only[h8]
  have y:3/4*(G (D+1)*G (D+2)*(3*(p:Q)/l))<=3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
   have h1:=mul_le_mul_of_nonneg_left h6 (by positivity:0<=3/4*(G (D+1)*G (D+2)));linarith only[h1,show 3/4*(G (D+1)*G (D+2))*(1/G (m+mp+7))=3/4*(G (D+1)*G (D+2)/G (m+mp+7)) by ring,show 3/4*(G (D+1)*G (D+2))*(3*(p:Q)/l)=3/4*(G (D+1)*G (D+2)*(3*(p:Q)/l)) by ring]
  have h9:5/2+3/4*(G (D+1)*G (D+2)*(3*(p:Q)/l))<=5/2+3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
   linarith only[y]
  refine le_trans ?_ h9;have h0:(0:Q)<(s:Q)+1:=(by positivity);have h3:(0:Q)<(p:Q)+2*(s:Q):=(by positivity);have n:(0:Q)<400*l*(3*(s:Q)+3)*(3*(p:Q)+2*(3*(s:Q))):=(by positivity);have hc:(5/2+3/4*(G (D+1)*G (D+2)*(3*(p:Q)/l))) -
   14/25*(P*e)=
   ((1000*l+225*(p:Q)*(2*(D:Q)+2)*(2*(D:Q)+4))*(3*(s:Q)+3)*(3*(p:Q)+2*(3*(s:Q))) -
    672*P*(3*(m:Q))*l) /
   (400*l*(3*(s:Q)+3)*(3*(p:Q)+2*(3*(s:Q)))):=by
   dsimp only[e];have hj:(m:Q)=(p:Q)+(s:Q):=(by exact_mod_cast t);have h1:(3*(s:Q)+3) ≠ 0:=(by positivity);have h2:(3*(p:Q)+2*(3*(s:Q))) ≠ 0:=(by positivity);rw[hj];push_cast;field_simp[h4.ne',h0.ne',h3.ne',h1,h2];ring
  rw[<- sub_nonneg,hc];refine div_nonneg ?_ n.le;have ep:(p:Q)=(p0:Q)+2:=(by exact_mod_cast (show (p:ℤ)=(p0:ℤ)+2 by omega));have he:2*(q:Q)=3*(p:Q)+(w:Q):=(by exact_mod_cast (show 2*(q:ℤ)=3*(p:ℤ)+(w:ℤ) by omega));have hf:2*(D:Q)=2*(p:Q)+2*(q:Q):=(by exact_mod_cast (show 2*(D:ℤ)=2*(p:ℤ)+2*(q:ℤ) by omega));have hk:3*(s:Q)=2*(p:Q)+(w:Q)+(r:Q):=(by exact_mod_cast (show 3*(s:ℤ)=2*(p:ℤ)+(w:ℤ)+(r:ℤ) by omega));have hl:3*(m:Q)=3*(p:Q)+3*(s:Q):=(by exact_mod_cast (show 3*(m:ℤ)=3*(p:ℤ)+3*(s:ℤ) by omega));dsimp only[P,l];rw[hf,hl,hk,he,ep];exact O h5 (by push_cast;ring)
lemma Rx (m mp D p q:ℕ) (d:4<=D) (b:m<=mp) (e:2*D<=mp) (f:p+q=D) (a:2<=p) (g:1<=q) (c:p<=2*q) :
 let P:Q:=(p:Q)^2+(p:Q)-1
 let X:Q:=G (D+p+2)
 let Y:Q:=G (q+1)
 let eps_q:Q:=(mp:Q)/(G (mp+1-q)*G (2*mp-q))
 (5/2<=7-8/G (D+2)-11/20*(X/Y+Y/X)-14/25*(1/P))/\
 (11/20*eps_q<=7/4 / (G (m+mp+7)))/\
 (eps_q<=1/6):=by
 intro P X Y eps_q;have t:8<=mp:=(by omega);have k:(0:Q)<G (mp+1-q):=by (try dsimp[G]);exact_mod_cast (show 0< mp+1-q by omega)
 have l:(0:Q)<G (2*mp-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*mp-q by omega)
 have w:(5:Q)<=P:=by
  dsimp only[P];have x:(2:Q)<=(p:Q):=(by exact_mod_cast a);nlinarith only[x]
 have n:5/2<=7-8/G (D+2)-11/20*(X/Y+Y/X)-14/25*(1/P):=by
  have y:8/G (D+2)<=4/3:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];have h6:(6:Q)<=G (D+2):=(by exact_mod_cast (show 6<=D+2 by omega));linarith only[h6]
  have z:1/P<=1/5:=by
   rw[div_le_div_iff₀ (by linarith only[w]) (by norm_num)];linarith only[w]
  have u:X/Y+Y/X<=26/5:=by
   have r:0< X:=by dsimp only[X];positivity
   have h:0< Y:=by dsimp only[Y];positivity
   have h0:Y<=X:=by dsimp only[X,Y];exact_mod_cast (show q+1<=D+p+2 by omega)
   have h4:X<=5*Y:=by dsimp only[X,Y];exact_mod_cast (show D+p+2<=5*(q+1) by omega)
   have v:26/5-(X/Y+Y/X)=(5*Y-X)*(5*X-Y)/(5*X*Y):=by
    field_simp[r.ne',h.ne'];ring
   have h7:0<=(5*Y-X)*(5*X-Y)/(5*X*Y):=div_nonneg (mul_nonneg (by linarith only[h4]) (by linarith only[h0,h])) (by positivity);linarith only[v,h7]
  linarith only[y,z,u]
 have h1:mp+2<=2*(mp+1-q):=(by omega);have h2:3*mp<=2*(2*mp-q):=(by omega);have h3:m+mp+7<=2*mp+7:=(by omega);have h5:(mp+2)*(3*mp)<=(2*(mp+1-q))*(2*(2*mp-q)):=Nat.mul_le_mul h1 h2;have s:11/20*eps_q<=7/4 / (G (m+mp+7)):=by
  dsimp only[eps_q];have hl:11/20*((mp:Q)/(G (mp+1-q)*G (2*mp-q)))=11*(mp:Q)/(20*G (mp+1-q)*G (2*mp-q)):=(by ring);have hr:7/4 / (G (m+mp+7))=7/(4*G (m+mp+7)):=(by ring);rw[hl,hr,div_le_div_iff₀ (by positivity) (by positivity)];have h8:4*44*mp*(m+mp+7)<=140*((mp+2)*(3*mp)):=(by nlinarith only[h3,t]);have i:4*44*mp*(m+mp+7)<=4*140*((mp+1-q)*(2*mp-q)):=by
   linarith only[h5,h8]
  have hQ:G (4*44*mp*(m+mp+7))<=G (4*140*((mp+1-q)*(2*mp-q))):=by
   (try dsimp[G]);exact_mod_cast i
  push_cast at hQ ⊢;linarith only[hQ]
 have j:eps_q<=1/6:=by
  dsimp only[eps_q];rw[div_le_div_iff₀ (mul_pos k l) (by norm_num)];have h9:24*mp<=(mp+2)*(3*mp):=(by nlinarith only[t]);have i:24*mp<=4*((mp+1-q)*(2*mp-q)):=(by linarith only[h5,h9]);have hQ:G (24*mp)<=G (4*((mp+1-q)*(2*mp-q))):=by (try dsimp[G]);exact_mod_cast i
  push_cast at hQ ⊢;linarith only[hQ]
 exact ⟨n,s,j⟩
lemma Y5 (m mp D p q:ℕ) (g:4<=D) (d:2*D<3*m) (c:m<=mp) (h:2*D<=mp) (b:p+q=D) (a:2<=p) (f:1<=q) (i:1<=m-p) (j:p*mp<=2*q*m) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+ G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))* ((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+ (q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q)):=by
 set s:ℕ:=m-p;have hl:m=p+s:=(by omega);have hj:p<=2*q:=(by nlinarith);have h6:p^2<=q*s:=(by nlinarith);have hm:2<=s:=by
  by_contra hc;have hs1':s=1:=(by omega);rw[hs1']at h6
  have:2*q< p+3:=by omega
  nlinarith
 have hv:8<=mp:=(by omega);set P:Q:=(p:Q)^2+(p:Q)-1;set e:Q:=((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)));set W1:Q:=P-14/25*(P*e+1/P);set X:Q:=G (D+p+2);set Y:Q:=G (q+1);set w:Q:=X*Y-11/20*(X/Y+Y/X);set k:Q:=(mp:Q)/(G (mp+1-q)*G (2*mp-q));set n:Q:=w*(1-11/20*k);have h7:=Hm p s a hm;have x:=Hn p q D a f b;dsimp only at h7 x;change 0<=W1/\W1^2<=_ at h7;change 0<=w/\w<=X*Y/\w^2<=_ at x;have u:=Rx m mp D p q g c h b a f hj;dsimp only at u;have h8:(0:Q)<G (mp+1-q):=by (try dsimp[G]);exact_mod_cast (show 0< mp+1-q by omega)
 have h9:(0:Q)<G (2*mp-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*mp-q by omega)
 have y:0<=k:=by dsimp only[k];positivity
 have r:k<=1/6:=u.2.2;have z:0<=n:=mul_nonneg x.1 (by linarith only[r]);have h0:n^2<=(G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q)):=by
  have h3 :
   (G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*
   ((q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q))=
   (G (D+p+1)*G (q+2))*((q:Q)*G (D+p+3))*(1-k):=by
   dsimp only[k];have e1:G (mp-q)=G (mp+1-q)-1:=by
    (try dsimp[G]);exact_mod_cast (show ((mp-q:ℕ):ℤ)=((mp+1-q:ℕ):ℤ)-1 by omega)
   have e2:G (2*mp+1-q)=G (2*mp-q)+1:=by
    (try dsimp[G]);exact_mod_cast (show ((2*mp+1-q:ℕ):ℤ)=((2*mp-q:ℕ):ℤ)+1 by omega)
   have e3:G (2*mp-q)-G (mp+1-q)+1=(mp:Q):=by
    (try dsimp[G]);exact_mod_cast (show ((2*mp-q:ℕ):ℤ)-((mp+1-q:ℕ):ℤ)+1=(mp:ℤ) by omega)
   rw[e1,e2,<- e3];field_simp[h8.ne',h9.ne'];ring
  rw[h3];have ho:(1-11/20*k)^2<=1-k:=(by nlinarith only[y,r]);have hw:=mul_le_mul x.2.2 ho (sq_nonneg _) (by positivity);linarith [show n^2=w^2*(1-11/20*k)^2 by dsimp only[n];ring]
 have ha:(G (p+1)*G (p+2)*G (m-p)/G (2*m-p))*((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p))=(G (p+1)*G (p+2)*(s:Q)/G (p+2*s))*((p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)):=by
  rw[show 2*m-p=p+2*s by omega,show 2*m+1-p=p+2*s+1 by omega,show m+1-p=s+1 by omega]
 have hg:(W1+n)^2<=(G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+(q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q)):=Vp (by positivity) (by positivity) (by positivity) (by positivity)
  h7.1 z (by rw[ha];exact h7.2) h0
 have hh:=U7 D (m+mp+7) g (by omega);set l:Q:=G (D+1)*G (D+2)*(1-8/G (D+2)^2-5/(2*G (m+mp+7)))
 suffices hsum_ge:l<=W1+n by
  have h4:0<=l:=by
   dsimp only[l];have h1:8/G (D+2)^2<=8/36:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];have hp:(6:Q)<=G (D+2):=(by exact_mod_cast (show 6<=D+2 by omega));nlinarith only[hp]
   have h2:5/(2*G (m+mp+7))<=5/30:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];have hq:(15:Q)<=G (m+mp+7):=(by exact_mod_cast (show 15<=m+mp+7 by omega));nlinarith only[hq]
   exact mul_nonneg (by positivity) (by linarith)
  have hr:l^2<=(W1+n)^2:=(by nlinarith only[h4,hsum_ge]);exact le_trans hh (le_trans hr hg)
 have hf:P+X*Y=G (D+1)*G (D+2)-1:=by
  have hD:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast b.symm);dsimp only[P,X,Y];push_cast;rw[hD];ring
 have hs:(5:Q)<=P:=by
  dsimp only[P];have hk:(2:Q)<=(p:Q):=(by exact_mod_cast a);nlinarith only[hk]
 have hb:X*Y<=G (D+1)*G (D+2):=by
  linarith only[hf,hs]
 have hd:5/2<=7-8/G (D+2)-11/20*(X/Y+Y/X)-14/25*(1/P):=u.1;have he:11/20*k<=7/4 / (G (m+mp+7)):=u.2.1;have v:11/20*w*k<=7/4*(G (D+1)*G (D+2)/G (m+mp+7)):=by
  have h1:11/20*w*k<=(11/20*k)*(X*Y):=by
   have ht:=mul_le_mul_of_nonneg_left x.2.1 (by positivity:0<=11/20*k);linarith only[ht,show 11/20*w*k=11/20*k*w by ring]
  have h2:(11/20*k)*(X*Y)<=(7/4 / (G (m+mp+7)))*(G (D+1)*G (D+2)):=mul_le_mul he hb (by dsimp only[X,Y];positivity) (by positivity);linarith only[h1,h2,show (7/4 / (G (m+mp+7)))*(G (D+1)*G (D+2))=7/4*(G (D+1)*G (D+2)/G (m+mp+7)) by ring]
 have t:14/25*(P*e)<=5/2+3/4*(G (D+1)*G (D+2)/G (m+mp+7)):=Sh m mp D p q d c h b a f i j;have h5:l=G (D+1)*G (D+2)-8+8/G (D+2) -
  5/2*(G (D+1)*G (D+2)/G (m+mp+7)):=by
  dsimp only[l];have hu:G (D+2) ≠ 0:=(by positivity);have hn:G (m+mp+7) ≠ 0:=(by positivity);have e1:G (D+1)=G (D+2)-1:=by push_cast;ring
  field_simp[hu,hn];rw[e1];ring
 have hi:W1+n=G (D+1)*G (D+2)-1 - 14/25*(P*e)-14/25*(1/P) -
  11/20*(X/Y+Y/X)-11/20*w*k:=by
  dsimp only[W1,n,w];linarith only[hf]
 linarith only[h5,hi,hd,v,t]
lemma Ho (D p q s:ℕ) (b:p+q=D) (c:1<=q) (d:4*q<=p) (e:1<=s) (a:s<=p+2*q) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let al_p:Q:=A*(s:Q)/G (p+2*s)
 let be_p:Q:=E*G (p+2*s+1)/G (s+1)
 let XD:Q:=G (4*D-q)/G (2*D-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/XD)*(be_p+F*XD):=by
 intro A B E F al_p be_p XD;set k:ℕ:=q-1;set u:ℕ:=p-4*q;have m:(q:Q)=(k:Q)+1:=by (try dsimp[G]);exact_mod_cast (show (q:ℤ)=(k:ℤ)+1 by omega)
 have ep:(p:Q)=4*(k:Q)+(u:Q)+4:=(by exact_mod_cast (show (p:ℤ)=4*(k:ℤ)+(u:ℤ)+4 by omega));have eD:(D:Q)=5*(k:Q)+(u:Q)+5:=(by exact_mod_cast (show (D:ℤ)=5*(k:ℤ)+(u:ℤ)+5 by omega));have n:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 set h:Q->Q:=fun x=> (A*x*(4*(D:Q)-(q:Q))+B*(2*(D:Q)-(q:Q))*((p:Q)+2*x))*(E*((p:Q)+2*x+1)*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q))*(x+1))*((D:Q)+2)^2 -
  ((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)*
  ((p:Q)+2*x)*(x+1)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))
 have t:(0:Q)<4*(D:Q)-(q:Q):=(by exact_mod_cast (show (0:ℤ)<4*(D:ℤ)-(q:ℤ) by omega));have v:(0:Q)<2*(D:Q)-(q:Q):=(by exact_mod_cast (show (0:ℤ)<2*(D:ℤ)-(q:ℤ) by omega));have l:(al_p+B/XD)*(be_p+F*XD) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  h (s:Q)/(((p:Q)+2*(s:Q))*((s:Q)+1)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*((D:Q)+2)^2):=by
  dsimp only[al_p,be_p,XD,h];have e4:G (4*D-q)=4*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((4*D-q:ℕ):ℤ)=4*(D:ℤ)-(q:ℤ) by omega)
  have e2:G (2*D-q)=2*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*D-q:ℕ):ℤ)=2*(D:ℤ)-(q:ℤ) by omega)
  rw[e4,e2];push_cast;have h1:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have h2:(s:Q)+1 ≠ 0:=(by positivity);have h3:(D:Q)+2 ≠ 0:=(by positivity);field_simp[h1,h2,h3,t.ne',v.ne']
 rw[<- sub_nonneg,l];refine div_nonneg ?_ (by positivity);set L:Q:=(p:Q)+2*(q:Q)-1;set w:Q:=(s:Q)-1;set y:Q:=(p:Q)+2*(q:Q)-(s:Q);have z:0< L:=by dsimp only[L];(try dsimp[G]);exact_mod_cast (show (0:ℤ)<(p:ℤ)+2*(q:ℤ)-1 by omega)
 have h0:0<=w:=by dsimp only[w];(try dsimp[G]);exact_mod_cast (show (0:ℤ)<=(s:ℤ)-1 by omega)
 have h4:0<=y:=by dsimp only[y];(try dsimp[G]);exact_mod_cast (show (0:ℤ)<=(p:ℤ)+2*(q:ℤ)-(s:ℤ) by omega)
 have h6:0<=h 1:=by
  have g:=Rb (k:ℤ) (u:ℤ) (by omega) (by omega);have f:=R g;dsimp only[h,A,B,E,F];rw[n];push_cast;rw[m,ep,eD];exact O f (by push_cast;ring)
 have h7:0<=h ((p:Q)+2*(q:Q)):=by
  have g:=Rc (k:ℤ) (u:ℤ) (by omega) (by omega);have f:=R g;dsimp only[h,A,B,E,F];rw[n];push_cast;rw[m,ep,eD];exact O f (by push_cast;ring)
 have h5:0<=4*h 1+h ((p:Q)+2*(q:Q))-h (2-(p:Q)-2*(q:Q)):=by
  have g:=Vy (k:ℤ) (u:ℤ) (by omega) (by omega);have f:=R g;dsimp only[h,A,B,E,F];rw[n];push_cast;rw[m,ep,eD];exact O f (by push_cast;ring)
 set u1:Q:=A*(4*(D:Q)-(q:Q))+2*B*(2*(D:Q)-(q:Q));set u0:Q:=B*(2*(D:Q)-(q:Q))*(p:Q);set v1:Q:=2*E*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q));set v0:Q:=E*((p:Q)+1)*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q));set K0:Q:=((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q));set c2:Q:=u1*v1*((D:Q)+2)^2-2*K0;set c1:Q:=(u1*v0+u0*v1)*((D:Q)+2)^2-((p:Q)+2)*K0;set c0:Q:=u0*v0*((D:Q)+2)^2-(p:Q)*K0;have r:∀ x:Q,h x=c2*x^2+c1*x+c0:=fun x=> by
  dsimp only[h,c2,c1,c0,u1,u0,v1,v0,K0];ring
 have i:2*L^2*h (s:Q)=2*h 1*y^2+(4*h 1+h ((p:Q)+2*(q:Q))-h (2-(p:Q)-2*(q:Q)))*w*y+2*h ((p:Q)+2*(q:Q))*w^2:=by
  simp only[r];dsimp only[L,w,y];ring
 have j:0<=2*L^2*h (s:Q):=by rw[i];positivity
 exact nonneg_of_mul_nonneg_right j (by positivity)
lemma Hq (m D p q s:ℕ) (c:p+q=D) (a:m=p+s) (d:1<=q) (e:4*q<=p) (b:p+2*q< s) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let al_p:Q:=A*(s:Q)/G (p+2*s)
 let be_p:Q:=E*G (p+2*s+1)/G (s+1)
 let Xmp:Q:=G (2*m-q)/G (m-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xmp)*(be_p+F*Xmp):=by
 intro A B E F al_p be_p Xmp;set i:ℕ:=q-1;set u:ℕ:=p-4*q;set t:ℕ:=s-(p+2*q);have r:(q:Q)=(i:Q)+1:=(by exact_mod_cast (show (q:ℤ)=(i:ℤ)+1 by omega));have w:(p:Q)=4*(i:Q)+(u:Q)+4:=(by exact_mod_cast (show (p:ℤ)=4*(i:ℤ)+(u:ℤ)+4 by omega));have x:(D:Q)=5*(i:Q)+(u:Q)+5:=(by exact_mod_cast (show (D:ℤ)=5*(i:ℤ)+(u:ℤ)+5 by omega));have v:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have h:(0:Q)<2*(p:Q)+2*(s:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show (0:ℤ)<2*(p:ℤ)+2*(s:ℤ)-(q:ℤ) by omega)
 have k:(0:Q)<(p:Q)+(s:Q)-(q:Q):=(by exact_mod_cast (show (0:ℤ)<(p:ℤ)+(s:ℤ)-(q:ℤ) by omega));have f:(al_p+B/Xmp)*(be_p+F*Xmp) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  ((A*(s:Q)*(2*(p:Q)+2*(s:Q)-(q:Q))+B*((p:Q)+(s:Q)-(q:Q))*((p:Q)+2*(s:Q)))*(E*((p:Q)+2*(s:Q)+1)*((p:Q)+(s:Q)-(q:Q))+F*(2*(p:Q)+2*(s:Q)-(q:Q))*((s:Q)+1))*((D:Q)+2)^2 -
   ((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)*
   ((p:Q)+2*(s:Q))*((s:Q)+1)*(2*(p:Q)+2*(s:Q)-(q:Q))*((p:Q)+(s:Q)-(q:Q))) /
  (((p:Q)+2*(s:Q))*((s:Q)+1)*(2*(p:Q)+2*(s:Q)-(q:Q))*((p:Q)+(s:Q)-(q:Q))*((D:Q)+2)^2):=by
  dsimp only[al_p,be_p,Xmp];have e1:G (2*m-q)=2*(p:Q)+2*(s:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*m-q:ℕ):ℤ)=2*(p:ℤ)+2*(s:ℤ)-(q:ℤ) by omega)
  have e2:G (m-q)=(p:Q)+(s:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((m-q:ℕ):ℤ)=(p:ℤ)+(s:ℤ)-(q:ℤ) by omega)
  rw[e1,e2];push_cast;have l:(0:Q)<(p:Q):=by (try dsimp[G]);exact_mod_cast (show 0< p by omega)
  have n:(0:Q)<(s:Q):=(by exact_mod_cast (show 0< s by omega));have y:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have z:(s:Q)+1 ≠ 0:=(by positivity);have h3:(D:Q)+2 ≠ 0:=(by positivity);have hxm1':2*((p:Q)+(s:Q))-(q:Q) ≠ 0:=(by linarith only[h]);field_simp[y,z,h3,h.ne',hxm1',k.ne']
 rw[<- sub_nonneg,f];refine div_nonneg ?_ (by positivity);have j:=Se (i:ℤ) (u:ℤ) (t:ℤ) (by omega) (by omega) (by omega);have g:=R j;have es:(s:Q)=(p:Q)+2*(q:Q)+(t:Q):=(by exact_mod_cast (show (s:ℤ)=(p:ℤ)+2*(q:ℤ)+(t:ℤ) by omega));dsimp only[A,B,E,F];rw[v];push_cast;rw[es,r,w,x];exact O g (by push_cast;ring)
lemma Xn (m mp D p q:ℕ) (a:m<=mp) (e:2*D<=mp) (b:p+q=D) (c:1<=q) (d:4*q<=p) (f:1<=m-p) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+ G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))* ((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+ (q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q)):=by
 have hd:4<=D:=(by omega);set s:ℕ:=m-p;have h4:m=p+s:=(by omega);set A:Q:=G (p+1)*G (p+2);set B:Q:=G (D+p+1)*G (q+2);set E:Q:=(p:Q)*G (p-1);set F:Q:=(q:Q)*G (D+p+3);set al_p:Q:=A*(s:Q)/G (p+2*s);set be_p:Q:=E*G (p+2*s+1)/G (s+1);have h6 :
  (G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*
  ((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+(q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q))=
  (al_p+B/(G (2*mp-q)/G (mp-q)))*
  (be_p+F*(G (2*mp+1-q)/G (mp+1-q))):=by
  dsimp only[al_p,be_p,A,B,E,F];rw[show m-p=s from rfl,show 2*m-p=p+2*s by omega,show 2*m+1-p=p+2*s+1 by omega,show m+1-p=s+1 by omega];have ha:G (mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp-q ≠ 0 by omega)
  have hb:G (2*mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-q ≠ 0 by omega)
  have hc:G (mp+1-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-q ≠ 0 by omega)
  field_simp[ha,hb,hc]
 rw[h6];refine Ir m mp D q al_p be_p B F hd a e (by omega)
  (by dsimp only[al_p,A];positivity) (by dsimp only[be_p,E];positivity)
  (by dsimp only[B];positivity) (by dsimp only[F];positivity) ?_
 set q0:ℕ:=q-1;set u:ℕ:=p-4*q;have h7:(q:Q)=(q0:Q)+1:=(by exact_mod_cast (show (q:ℤ)=(q0:ℤ)+1 by omega));have ep:(p:Q)=4*(q0:Q)+(u:Q)+4:=(by exact_mod_cast (show (p:ℤ)=4*(q0:ℤ)+(u:ℤ)+4 by omega));have eD:(D:Q)=5*(q0:Q)+(u:Q)+5:=(by exact_mod_cast (show (D:ℤ)=5*(q0:ℤ)+(u:ℤ)+5 by omega));have he:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 set Xq:Q:=G (2*mp-q)/G (mp-q);set XD:Q:=G (4*D-q)/G (2*D-q);set g:Q:=G (2*m-q)/G (m-q);have j:0< Xq:=div_pos (by exact_mod_cast (show 0<2*mp-q by omega)) (by exact_mod_cast (show 0< mp-q by omega));have r:A*F<=B*E:=by
  have t:=Sc (q0:ℤ) (u:ℤ) (by omega) (by omega);have i:=R t;rw[<- sub_nonneg];dsimp only[A,B,E,F];rw[he];push_cast;rw[h7,ep,eD];exact O i (by push_cast;ring)
 have y:g^2<=(G (p+2*s)*G (p+2*s+1))/((s:Q)*G (s+1)):=by
  dsimp only[g];have z:(0:Q)<G (m-q):=by (try dsimp[G]);exact_mod_cast (show 0< m-q by omega)
  rw[div_pow,div_le_div_iff₀ (sq_pos_of_pos z) (by positivity)];have t:=Sd (q0:ℤ) (u:ℤ) ((s-1:ℕ):ℤ) (by omega) (by omega) (by omega);have i:=R t;have es:(s:Q)=G (s-1)+1:=by (try dsimp[G]);exact_mod_cast (show (s:ℤ)=((s-1:ℕ):ℤ)+1 by omega)
  have hf:G (m-q)=(p:Q)+(s:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((m-q:ℕ):ℤ)=(p:ℤ)+(s:ℤ)-(q:ℤ) by omega)
  have h8:G (2*m-q)=2*(p:Q)+2*(s:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*m-q:ℕ):ℤ)=2*(p:ℤ)+2*(s:ℤ)-(q:ℤ) by omega)
  rw[<- sub_nonneg,hf,h8];push_cast;rw[h7,ep,es];exact O i (by push_cast;ring)
 have h:al_p*F*g^2<=B*be_p:=by
  have h1:(A*F)*g^2<=(B*E)*((G (p+2*s)*G (p+2*s+1))/((s:Q)*G (s+1))):=mul_le_mul r y (sq_nonneg _) (by dsimp only[B,E];positivity);have h2:al_p*F*g^2=((s:Q)/G (p+2*s))*((A*F)*g^2):=by
   dsimp only[al_p];ring
  have h3:B*be_p=((s:Q)/G (p+2*s))*((B*E)*((G (p+2*s)*G (p+2*s+1))/((s:Q)*G (s+1)))):=by
   dsimp only[be_p];have hg:(s:Q) ≠ 0:=(by exact_mod_cast (show s ≠ 0 by omega));have h5:G (p+2*s) ≠ 0:=(by positivity);have h9:G (s+1) ≠ 0:=(by positivity);field_simp[hg,h5,h9]
  rw[h2,h3];exact mul_le_mul_of_nonneg_left h1 (by positivity)
 by_cases hs_le:s<=p+2*q
 ·
  have k:XD<=g:=by
   dsimp only[XD,g];rw[div_le_div_iff₀ (by exact_mod_cast (show 0<2*D-q by omega)) (by exact_mod_cast (show 0< m-q by omega))];have h1:4*D-q=2*(2*D-q)+q:=(by omega);have h2:2*m-q=2*(m-q)+q:=(by omega);have h3:m-q<=2*D-q:=(by omega);have l:(4*D-q)*(m-q)<=(2*m-q)*(2*D-q):=by rw[h1,h2];nlinarith only[h3]
   exact_mod_cast l
  have v:Xq<=XD:=by
   dsimp only[Xq,XD];rw[div_le_div_iff₀ (by exact_mod_cast (show 0< mp-q by omega)) (by exact_mod_cast (show 0<2*D-q by omega))];have h1:2*mp-q=2*(mp-q)+q:=(by omega);have h2:4*D-q=2*(2*D-q)+q:=(by omega);have h3:2*D-q<=mp-q:=(by omega);have l:(2*mp-q)*(2*D-q)<=(4*D-q)*(mp-q):=by rw[h1,h2];nlinarith only[h3]
   exact_mod_cast l
  have x:al_p*F*XD^2<=B*be_p:=by
   have hh:XD^2<=g^2:=by
    have h0:0<=XD:=by dsimp only[XD];positivity
    nlinarith only[h0,k]
   have hi:0<=al_p*F:=by dsimp only[al_p,A,F];positivity
   nlinarith only[h,hh,hi]
  have w:=Gn (by dsimp only[al_p,A];positivity) (by dsimp only[F];positivity)
   j v x
  exact le_trans (Ho D p q s b c d f hs_le) w
 ·
  push Not at hs_le;have n:Xq<=g:=by
   dsimp only[Xq,g];rw[div_le_div_iff₀ (by exact_mod_cast (show 0< mp-q by omega)) (by exact_mod_cast (show 0< m-q by omega))];have h1:2*mp-q=2*(mp-q)+q:=(by omega);have h2:2*m-q=2*(m-q)+q:=(by omega);have h3:m-q<=mp-q:=(by omega);have l:(2*mp-q)*(m-q)<=(2*m-q)*(mp-q):=by rw[h1,h2];nlinarith only[h3]
   exact_mod_cast l
  have w:=Gn (by dsimp only[al_p,A];positivity) (by dsimp only[F];positivity)
   j n h
  exact le_trans (Hq m D p q s b h4 c d hs_le) w
lemma Ku {a:ℤ}(h:0< a):(0:Q)<(a:Q):=by exact_mod_cast h
lemma I0 {a:ℤ}(h:a<=0):(a:Q)<=(0:Q):=by exact_mod_cast h
lemma Si {a b:ℤ}(h:a<=b):(a:Q)<=(b:Q):=by exact_mod_cast h
lemma Bc {a b:Q}(ha:0< a)(h:a=b):0< b:=h ▸ ha
lemma Id {a b:Q}(ha:a<=0)(h:a=b):b<=0:=h ▸ ha
lemma Ab {a:Q}(h:a<=0):0<=-a:=neg_nonneg.mpr h
lemma Bd {a b:Q}(h:a<=b):0<=b-a:=sub_nonneg.mpr h
lemma Y6 (a b c d x y:Q) : a*x*x*x+b*x*x*y+c*x*y*y+d*y*y*y= a*x^3+b*x^2*y+c*x*y^2+d*y^3:=by ring
lemma Yp (a b c x y:Q) : (3*a*x+b*y)*(3*a*x+b*y)=(3*a*x+b*y)^2/\ 4*a*(3*a*x*x+2*b*x*y+c*y*y)= 4*a*(3*a*x^2+2*b*x*y+c*y^2):=⟨by ring,by ring⟩
lemma K8 (A B E F a b p q:Q) :
 let xdn:=4*p+3*q
 let xdd:=2*p+q
 let u1:=A*xdn+2*B*xdd
 let u0:=B*xdd*p
 let v1:=2*E*xdd+F*xdn
 let v0:=E*(p+1)*xdd+F*xdn
 let d2:=u1*v1*a-2*xdn*xdd*b
 let d1:=(u1*v0+u0*v1)*a-(p+2)*xdn*xdd*b
 let d0:=u0*v0*a-p*xdn*xdd*b
 let a1:=4*(A+B)
 let a0:=(A+2*B)*p
 let b2p:=4*(E+F)
 let b1p:=2*E*(p+1)+F*(p+4)
 let b0p:=F*p
 let c3:=a1*b2p*a-16*b
 let c2:=(a1*b1p+a0*b2p)*a-(12*p+16)*b
 let c1:=(a1*b0p+a0*b1p)*a-(2*p^2+12*p)*b
 let c0:=a0*b0p*a-2*p^2*b
 let sn:=p*(2*p+q)
 let sd:=2*q
 4*p*(d2*sn^2+d1*sn*sd+d0*sd^2)=xdd*(c3*sn^3+c2*sn^2*sd+c1*sn*sd^2+c0*sd^3):=by
 intro xdn xdd u1 u0 v1 v0 d2 d1 d0 a1 a0 b2p b1p b0p c3 c2 c1 c0 sn sd;dsimp only[d2,d1,d0,u1,u0,v1,v0,c3,c2,c1,c0,a1,a0,b2p,b1p,b0p,sn,sd,xdn,xdd];ring
lemma Iy (p q D s:ℕ)(g a:Q) (l:4<=D) (i:p+q=D) (h:2<=p) (j:1<=q) (k:2<=s) (b:0< g) (c:0< a) (f:a<=7-8/G (D+2)-14/25*(1/((p:Q)^2+(p:Q)-1)) - 11/20*(G (D+p+2)/G (q+1)+G (q+1)/G (D+p+2))) (d:7/25*((p:Q)^2+(p:Q)-1)/a+(p:Q)/2-1<=(s:Q)) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/g)*(be_p+F*g):=by
 intro al_p be_p B F;set P:Q:=(p:Q)^2+(p:Q)-1;set e:Q:=((p:Q)+(s:Q))/(((s:Q)+1)*((p:Q)+2*(s:Q)));set W1:Q:=P-14/25*(P*e+1/P);set X:Q:=G (D+p+2);set Y:Q:=G (q+1);set z:Q:=X*Y-11/20*(X/Y+Y/X);have v:=Hm p s h k;have w:=Hn p q D h j i;dsimp only at v w;change 0<=W1/\W1^2<=al_p*be_p at v;change 0<=z/\z<=X*Y/\z^2<=B*F at w;have x:(B/g)*(F*g)=B*F:=(by field_simp[b.ne']);have h4:(W1+z)^2<=(al_p+B/g)*(be_p+F*g):=Vp (by dsimp only[al_p];positivity) (by dsimp only[B];positivity)
  (by dsimp only[be_p];positivity) (by dsimp only[F];positivity)
  v.1 w.1 v.2 (by rw[x];exact w.2.2)
 have h5:=Rw D;set m:Q:=G (D+1)*G (D+2)*(1-8/G (D+2)^2);have r:0<=m:=by
  dsimp only[m];have ha:(6:Q)<=G (D+2):=(by exact_mod_cast (show 6<=D+2 by omega));have h8:8/G (D+2)^2<=1:=by
   rw[div_le_one (by positivity)];nlinarith only[ha]
  exact mul_nonneg (by positivity) (by linarith only[h8])
 have h0:(2:Q)<=(p:Q):=(by exact_mod_cast h);have hb:(5:Q)<=P:=by dsimp only[P];nlinarith only[h0]
 have n:0<2*(s:Q)+2-(p:Q):=by
  have h1:0<7/25*P/a:=(by positivity);linarith only[d,h1]
 have h6:e<=1/(2*(s:Q)+2-(p:Q)):=by
  dsimp only[e];rw[div_le_div_iff₀ (by positivity) n];have hc:1*(((s:Q)+1)*((p:Q)+2*(s:Q))) -
   ((p:Q)+(s:Q))*(2*(s:Q)+2-(p:Q))=(p:Q)*((p:Q)-1):=by ring
  have hd:0<=(p:Q)*((p:Q)-1):=(by nlinarith only[h0]);linarith only[hc,hd]
 have y:14/25*(P*e)<=a:=by
  have h1:14/25*(P*e)<=14/25*(P*(1/(2*(s:Q)+2-(p:Q)))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by linarith only[hb])) (by norm_num);have h2:14/25*(P*(1/(2*(s:Q)+2-(p:Q))))<=a:=by
   have he:14/25*(P*(1/(2*(s:Q)+2-(p:Q))))=(14/25*P)/(2*(s:Q)+2-(p:Q)):=(by ring);rw[he,div_le_iff₀ n];have h3:7/25*P<=a*((s:Q)+1-(p:Q)/2):=by
    have h3':=(div_le_iff₀ c).mp (by linarith only[d]:7/25*P/a<=(s:Q)+1-(p:Q)/2);linarith only[h3']
   linarith only[h3]
  exact le_trans h1 h2
 have h9:P+X*Y=G (D+1)*G (D+2)-1:=by
  have hD:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast i.symm);dsimp only[P,X,Y];push_cast;rw[hD];ring
 have t:m=G (D+1)*G (D+2)-8+8/G (D+2):=by
  dsimp only[m];have hf:G (D+2) ≠ 0:=(by positivity);have e1:G (D+1)=G (D+2)-1:=by push_cast;ring
  field_simp[hf];rw[e1];ring
 have h7:W1+z=G (D+1)*G (D+2)-1 - 14/25*(P*e) -
  14/25*(1/P)-11/20*(X/Y+Y/X):=by
  dsimp only[W1,z];linarith only[h9]
 have u:m<=W1+z:=(by linarith only[t,h7,f,y]);have hg:m^2<=(W1+z)^2:=(by nlinarith only[r,u]);exact le_trans h5 (le_trans hg h4)
lemma Sj (D p q:ℕ)(a:p+q=D)(b:2<=p)(c:1<=q) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 0<4*(A+B)*(4*(E+F))*D2sq-16*Tn:=by
 intro A B E F D2sq Tn;have g:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have i:(D:Q)=(p:Q)+(q:Q):=by (try dsimp[G]);exact_mod_cast a.symm
 have h:4*(A+B)*(4*(E+F))*D2sq-16*Tn=16*(((D:Q)+2)^2*(4*(q:Q)+2)*(4*(D:Q)+4*(p:Q)+6) -
  15*((D:Q)+1)^2):=by
  dsimp only[A,B,E,F,D2sq,Tn];rw[g];push_cast;rw[i];ring
 rw[h];have d:(2:Q)<=(p:Q):=(by exact_mod_cast b);have e:(1:Q)<=(q:Q):=(by exact_mod_cast c);have f:(3:Q)<=(D:Q):=(by linarith only[i,d,e]);have j:(6:Q)*26<=(4*(q:Q)+2)*(4*(D:Q)+4*(p:Q)+6):=(by nlinarith only[d,e,f]);have k:((D:Q)+1)^2<((D:Q)+2)^2:=(by nlinarith only[f]);have l:(0:Q)<((D:Q)+1)^2:=(by positivity);nlinarith only[j,k,l]
lemma Iz {a d g h c b s:Q} (k:0< b) (i:0< a) (e:c<=s*b) (j:0<=a*c^3+d*c^2*b+g*c*b^2+h*b^3) (f:(3*a*c+d*b)^2<= 4*a*(3*a*c^2+2*d*c*b+g*b^2)) : 0<=a*s^3+d*s^2+g*s+h:=by
 set t:Q:=s*b-c;have u:0<=t:=by dsimp only[t];linarith only[e]
 set m:Q:=3*a*c+d*b;set p:Q:=3*a*c^2+2*d*c*b+g*b^2;set q:Q:=a*c^3+d*c^2*b+g*c*b^2+h*b^3;have r:4*a*b^3*(a*s^3+d*s^2+g*s+h)=t*(2*a*t+m)^2+(4*a*p-m^2)*t+4*a*q:=by
  dsimp only[t,m,p,q];ring
 have l:0<=t*(2*a*t+m)^2+(4*a*p-m^2)*t+4*a*q:=add_nonneg (add_nonneg (mul_nonneg u (sq_nonneg _)) (mul_nonneg (by linarith only[f]) u))
  (mul_nonneg (by linarith only[i]) j)
 have n:0<4*a*b^3:=(by positivity);rw[<- r]at l;exact nonneg_of_mul_nonneg_right l n
lemma Iw {c d f a x:Q} (g:0<=c) (h:x<=a) (e:0<=c*a^2+d*a+f) (b:2*c*a+d<=0) : 0<=c*x^2+d*x+f:=by
 have i:c*x^2+d*x+f=(c*a^2+d*a+f)+(-(2*c*a+d))*(a-x)+c*(a-x)^2:=(by ring);rw[i];exact add_nonneg (add_nonneg e (mul_nonneg (by linarith only[b]) (by linarith only[h])))
  (mul_nonneg g (sq_nonneg _))
lemma V7 {c d e a b x:Q} (f:0< c) (h:a<=x) (i:x<=b) (j:0<=c*a^2+d*a+e) (k:0<=c*b^2+d*b+e) (g:0<=2*c*a+d\/2*c*b+d<=0\/d^2<=4*c*e) : 0<=c*x^2+d*x+e:=by
 rcases g with hda | hdb | hdisc
 . have l:c*x^2+d*x+e=(c*a^2+d*a+e)+(2*c*a+d)*(x-a)+c*(x-a)^2:=(by ring);rw[l];exact add_nonneg (add_nonneg j (mul_nonneg hda (by linarith only[h]))) (mul_nonneg f.le (sq_nonneg _))
 . exact Iw f.le i k hdb
 . have l:4*c*(c*x^2+d*x+e)=(2*c*x+d)^2+(4*c*e-d^2):=(by ring);have m:0<=4*c*(c*x^2+d*x+e):=by
    rw[l];exact add_nonneg (sq_nonneg _) (by linarith only[hdisc])
   exact nonneg_of_mul_nonneg_right m (by positivity)
lemma Hr {A B E F p b c s1 a:Q} (hp:1<=p) (e:0<=A*F) (f:0< s1) (d:s1<=a) (g:A*F*b^2*a*(a+1)<=B*E*c^2*(p+2*a)*(p+2*a+1)) : A*F*b^2*s1*(s1+1)<=B*E*c^2*(p+2*s1)*(p+2*s1+1):=by
 have r:0< a:=lt_of_lt_of_le f d;have h:0<(p+2*s1)*(p+2*s1+1):=(by positivity);have i:0<(p+2*a)*(p+2*a+1):=(by positivity);have j:s1*(s1+1)/((p+2*s1)*(p+2*s1+1))<=a*(a+1)/((p+2*a)*(p+2*a+1)):=by
  rw[div_le_div_iff₀ h i];have l:a*(a+1)*((p+2*s1)*(p+2*s1+1)) -
   s1*(s1+1)*((p+2*a)*(p+2*a+1))=
   (a-s1)*(p^2*(s1+a+1)+p*(s1+a+1)+(4*p-2)*s1*a):=by ring
  have s:0<=4*p-2:=(by linarith only[hp]);have m:0<=(a-s1)*(p^2*(s1+a+1)+p*(s1+a+1)+(4*p-2)*s1*a):=mul_nonneg (by linarith only[d]) (by positivity);linarith only[l,m]
 have t:A*F*b^2*(s1*(s1+1)/((p+2*s1)*(p+2*s1+1)))<=A*F*b^2*(a*(a+1)/((p+2*a)*(p+2*a+1))):=mul_le_mul_of_nonneg_left j (mul_nonneg e (sq_nonneg _));have u:A*F*b^2*(a*(a+1)/((p+2*a)*(p+2*a+1)))<=B*E*c^2:=by
  have n:A*F*b^2*(a*(a+1)/((p+2*a)*(p+2*a+1)))=(A*F*b^2*a*(a+1))/((p+2*a)*(p+2*a+1)):=(by ring);rw[n,div_le_iff₀ i];linarith only[g,show B*E*c^2*((p+2*a)*(p+2*a+1))=B*E*c^2*(p+2*a)*(p+2*a+1) by ring]
 have q:=le_trans t u;have k:A*F*b^2*(s1*(s1+1)/((p+2*s1)*(p+2*s1+1)))=(A*F*b^2*s1*(s1+1))/((p+2*s1)*(p+2*s1+1)):=(by ring);rw[k,div_le_iff₀ h]at q;linarith only[q,show B*E*c^2*((p+2*s1)*(p+2*s1+1))=B*E*c^2*(p+2*s1)*(p+2*s1+1) by ring]
lemma Oi {d b p a x:Q} (e:1<=p) (g:0<=b) (c:d<=b) (j:0<=a) (h:a<=x) (i:d*(a+1)*(4*a+p)^2-4*b*a*(p+2*a)*(p+2*a+1)<=0) (f:d*((4*a+p)^2+8*(a+1)*(4*a+p)) - 4*b*(12*a^2+(8*p+4)*a+p*(p+1))<=0) : d*(x+1)*(4*x+p)^2-4*b*x*(p+2*x)*(p+2*x+1)<=0:=by
 set u:Q:=x-a;have w:0<=u:=by dsimp only[u];linarith only[h]
 set H:Q->Q:=fun t=> d*(t+1)*(4*t+p)^2-4*b*t*(p+2*t)*(p+2*t+1);set n:Q:=d*((4*a+p)^2+8*(a+1)*(4*a+p)) -
  4*b*(12*a^2+(8*p+4)*a+p*(p+1))
 set k:Q:=48*(d-b)*a+(8*d*(p+2)-4*b*(4*p+2));have l:H x=H a+n*u+k*u^2+16*(d-b)*u^3:=by
  dsimp only[H,n,k,u];ring
 have m:k<=0:=by
  have q:k=(d-b)*(48*a+8*p+16)-8*b*(p-1):=by dsimp only[k];ring
  rw[q];have y:(d-b)*(48*a+8*p+16)<=0:=mul_nonpos_of_nonpos_of_nonneg (by linarith only[c]) (by linarith only[j,e]);have z:0<=8*b*(p-1):=mul_nonneg (by linarith only[g]) (by linarith only[e]);linarith only[y,z]
 have r:n*u<=0:=mul_nonpos_of_nonpos_of_nonneg f w;have s:k*u^2<=0:=mul_nonpos_of_nonpos_of_nonneg m (sq_nonneg u);have v:16*(d-b)*u^3<=0:=mul_nonpos_of_nonpos_of_nonneg (by linarith only[c]) (by positivity);change H x<=0;linarith only[l,i,r,s,v]
lemma Jc {d c p a b x:Q} (i:1<=p) (j:0<=c) (l:0<=a) (e:a<=x) (g:x<=b) (h:d*(a+1)*(4*a+p)^2-4*c*a*(p+2*a)*(p+2*a+1)<=0) (f:d*((4*a+p)^2+8*(a+1)*(4*a+p)) - 4*c*(12*a^2+(8*p+4)*a+p*(p+1))<=0) (k:d*(b+1)*(4*b+p)^2-4*c*b*(p+2*b)*(p+2*b+1)<=0) : d*(x+1)*(4*x+p)^2-4*c*x*(p+2*x)*(p+2*x+1)<=0:=by
 by_cases hle:d<=c
 . exact Oi i j hle l e h f
 . push Not at hle
   by_cases hab:a=b
   . have q:x=a:=(by linarith only[e,g,hab]);rw[q];exact h
   . set L:Q:=b-a;set u:Q:=x-a;set v:Q:=b-x;have hL:0< L:=by dsimp only[L];have:a< b:=lt_of_le_of_ne (le_trans e g) hab;linarith only[this]
     have hu:0<=u:=by dsimp only[u];linarith only[e]
     have hv:0<=v:=by dsimp only[v];linarith only[g]
     set H:Q->Q:=fun t=> d*(t+1)*(4*t+p)^2-4*c*t*(p+2*t)*(p+2*t+1);set r:Q:=d*((4*a+p)^2+8*(a+1)*(4*a+p)) -
      4*c*(12*a^2+(8*p+4)*a+p*(p+1))
     have s:L^2*H x=u^2*H b+(L+u)*v*H a+u*L*v*r -
      16*(d-c)*u^2*L^2*v:=by
      dsimp only[H,r,L,u,v];ring
     have w:u^2*H b<=0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) k;have y:(L+u)*v*H a<=0:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith only[hL,hu]) hv) h;have z:u*L*v*r<=0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) f;have h0:0<=16*(d-c)*u^2*L^2*v:=mul_nonneg (mul_nonneg (mul_nonneg (by linarith only[hle]) (sq_nonneg u)) (sq_nonneg L)) hv;have h1:L^2*H x<=0:=(by linarith only[s,w,y,z,h0]);have h2:0< L^2:=sq_pos_of_pos hL;have n:0<=L^2*(-H x):=(by linarith only[h1]);have m:=nonneg_of_mul_nonneg_right n h2;change H x<=0;linarith only[m]
lemma Jt {c d p a b x:Q} (e:a<=x) (f:x<=b) (g:0<=-(c*(a+1)*(4*a+p)^2-4*d*a*(p+2*a)*(p+2*a+1))) (j:0<=-(c*(b+1)*(4*b+p)^2-4*d*b*(p+2*b)*(p+2*b+1))) (h:0<=3*(-(c*(a+1)*(4*a+p)^2-4*d*a*(p+2*a)*(p+2*a+1)))+ (b-a)*(-(c*((4*a+p)^2+8*(a+1)*(4*a+p)) - 4*d*(12*a^2+(8*p+4)*a+p*(p+1))))) (i:0<=3*(-(c*(b+1)*(4*b+p)^2-4*d*b*(p+2*b)*(p+2*b+1))) - (b-a)*(-(c*((4*b+p)^2+8*(b+1)*(4*b+p)) - 4*d*(12*b^2+(8*p+4)*b+p*(p+1))))) : c*(x+1)*(4*x+p)^2-4*d*x*(p+2*x)*(p+2*x+1)<=0:=by
 by_cases hab:a=b
 . have q:x=a:=(by linarith only[e,f,hab]);rw[q];linarith only[g]
 . set L:Q:=b-a;set u:Q:=x-a;set v:Q:=b-x;have y:0< L:=by dsimp only[L];have:a< b:=lt_of_le_of_ne (le_trans e f) hab;linarith only[this]
   have s:0<=u:=by dsimp only[u];linarith only[e]
   have w:0<=v:=by dsimp only[v];linarith only[f]
   set k:Q->Q:=fun t=> -(c*(t+1)*(4*t+p)^2-4*d*t*(p+2*t)*(p+2*t+1))
   set l:Q->Q:=fun t=> -(c*((4*t+p)^2+8*(t+1)*(4*t+p)) -
    4*d*(12*t^2+(8*p+4)*t+p*(p+1)))
   have r:L^3*k x=k a*v^3+(3*k a+L*l a)*u*v^2+(3*k b-L*l b)*u^2*v+k b*u^3:=by
    dsimp only[k,l,L,u,v];ring
   have m:0<=L^3*k x:=by
    rw[r]
    exact add_nonneg (add_nonneg (add_nonneg
     (mul_nonneg g (by positivity))
     (mul_nonneg (mul_nonneg h s) (sq_nonneg v)))
     (mul_nonneg (mul_nonneg i (sq_nonneg u)) w))
     (mul_nonneg j (by positivity))
   have n:=nonneg_of_mul_nonneg_right m (by positivity);dsimp only[k]at n;linarith only[n]
lemma Ok (D p q s:ℕ) (b:p+q=D) (c:2<=p) (d:1<=q) (e:1<=s) (a :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let xdn:Q:=4*(D:Q)-(q:Q)
 let xdd:Q:=2*(D:Q)-(q:Q)
 let u1:Q:=A*xdn+2*B*xdd
 let u0:Q:=B*xdd*(p:Q)
 let v1:Q:=2*E*xdd+F*xdn
 let v0:Q:=E*((p:Q)+1)*xdd+F*xdn
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 let d2:Q:=u1*v1*D2sq-2*xdn*xdd*Tn
 let d1:Q:=(u1*v0+u0*v1)*D2sq-((p:Q)+2)*xdn*xdd*Tn
 let d0:Q:=u0*v0*D2sq-(p:Q)*xdn*xdd*Tn
 0<=d2*(s:Q)^2+d1*(s:Q)+d0) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let XD:Q:=G (4*D-q)/G (2*D-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/XD)*(be_p+F*XD):=by
 intro al_p be_p B F XD;dsimp only at a;have f:(0:Q)<4*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show (0:ℤ)<4*(D:ℤ)-(q:ℤ) by omega)
 have g:(0:Q)<2*(D:Q)-(q:Q):=(by exact_mod_cast (show (0:ℤ)<2*(D:ℤ)-(q:ℤ) by omega));have e4:G (4*D-q)=4*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((4*D-q:ℕ):ℤ)=4*(D:ℤ)-(q:ℤ) by omega)
 have e2:G (2*D-q)=2*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*D-q:ℕ):ℤ)=2*(D:ℤ)-(q:ℤ) by omega)
 have j:(0:Q)<(p:Q):=by (try dsimp[G]);exact_mod_cast (show 0< p by omega)
 have h:(0:Q)<((p:Q)+2*(s:Q))*((s:Q)+1)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*((D:Q)+2)^2:=(by positivity);rw[<- sub_nonneg];have i:(al_p+B/XD)*(be_p+F*XD) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  ((((G (p+1)*G (p+2)*(4*(D:Q)-(q:Q))+2*B*(2*(D:Q)-(q:Q)))*(2*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q)))*((D:Q)+2)^2 -
   2*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))*(s:Q)^2+
  (((G (p+1)*G (p+2)*(4*(D:Q)-(q:Q))+2*B*(2*(D:Q)-(q:Q)))*(((p:Q)*G (p-1))*((p:Q)+1)*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q)))+(B*(2*(D:Q)-(q:Q))*(p:Q))*(2*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q))))*((D:Q)+2)^2 -
   ((p:Q)+2)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))*(s:Q)+
  ((B*(2*(D:Q)-(q:Q))*(p:Q))*(((p:Q)*G (p-1))*((p:Q)+1)*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q)))*((D:Q)+2)^2 -
   (p:Q)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15))))) /
  (((p:Q)+2*(s:Q))*((s:Q)+1)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*((D:Q)+2)^2):=by
  dsimp only[al_p,be_p,XD];rw[e4,e2];push_cast;have k:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have l:(s:Q)+1 ≠ 0:=(by positivity);have m:(D:Q)+2 ≠ 0:=(by positivity);field_simp[k,l,m,f.ne',g.ne'];ring
 rw[i];exact div_nonneg a h.le
lemma Ol (D p q s:ℕ) (b:p+q=D) (c:2<=p) (_hq1:1<=q) (d:1<=s) (a :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 let a1:Q:=4*(A+B)
 let a0:Q:=(A+2*B)*(p:Q)
 let b2p:Q:=4*(E+F)
 let b1p:Q:=2*E*((p:Q)+1)+F*((p:Q)+4)
 let b0p:Q:=F*(p:Q)
 let c3:Q:=a1*b2p*D2sq-16*Tn
 let c2:Q:=(a1*b1p+a0*b2p)*D2sq-(12*(p:Q)+16)*Tn
 let c1:Q:=(a1*b0p+a0*b1p)*D2sq-(2*(p:Q)^2+12*(p:Q))*Tn
 let c0:Q:=a0*b0p*D2sq-2*(p:Q)^2*Tn
 0<=c3*(s:Q)^3+c2*(s:Q)^2+c1*(s:Q)+c0) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xm:Q:=(4*(s:Q)+(p:Q))/(2*(s:Q))
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xm)*(be_p+F*Xm):=by
 intro al_p be_p B F Xm;dsimp only at a;set A:Q:=G (p+1)*G (p+2);set E:Q:=(p:Q)*G (p-1);have e:(0:Q)<(s:Q):=by (try dsimp[G]);exact_mod_cast (show 0< s by omega)
 have h:(0:Q)<(p:Q):=(by exact_mod_cast (show 0< p by omega));have f:(0:Q)<2*((p:Q)+2*(s:Q))*((s:Q)+1)*(4*(s:Q)+(p:Q))*((D:Q)+2)^2:=by
  positivity
 rw[<- sub_nonneg];have g:(al_p+B/Xm)*(be_p+F*Xm) -
  G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=
  (((4*(A+B)*(4*(E+F))*((D:Q)+2)^2-16*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))*(s:Q)^3+((4*(A+B)*(2*E*((p:Q)+1)+F*((p:Q)+4))+(A+2*B)*(p:Q)*(4*(E+F)))*((D:Q)+2)^2 -
   (12*(p:Q)+16)*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))*(s:Q)^2+
   ((4*(A+B)*(F*(p:Q))+(A+2*B)*(p:Q)*(2*E*((p:Q)+1)+F*((p:Q)+4)))*((D:Q)+2)^2 -
    (2*(p:Q)^2+12*(p:Q))*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))*(s:Q)+
   ((A+2*B)*(p:Q)*(F*(p:Q))*((D:Q)+2)^2 -
    2*(p:Q)^2*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15))))) /
  (2*((p:Q)+2*(s:Q))*((s:Q)+1)*(4*(s:Q)+(p:Q))*((D:Q)+2)^2):=by
  dsimp only[al_p,be_p,Xm,A,E];push_cast;have i:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have j:(s:Q)+1 ≠ 0:=(by positivity);have k:(D:Q)+2 ≠ 0:=(by positivity);have l:4*(s:Q)+(p:Q) ≠ 0:=(by positivity);field_simp[i,j,k,l,e.ne'];ring
 rw[g];exact div_nonneg a f.le
lemma V4 (m mp D p q:ℕ) (a:2*D<=mp) (b:p+q=D) (c:2<=p) (d:1<=q) (e:1<=m-p) (f:2*q*m< p*mp) :
 let s:ℕ:=m-p
 let Xq:Q:=G (2*mp-q)/G (mp-q)
 0< Xq/\
 Xq<=G (4*D-q)/G (2*D-q)/\
 Xq<=(4*(s:Q)+(p:Q))/(2*(s:Q)):=by
 intro s Xq;have k:m=p+s:=(by omega);have g:(0:Q)<G (mp-q):=by (try dsimp[G]);exact_mod_cast (show 0< mp-q by omega)
 have h:(0:Q)<G (2*mp-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*mp-q by omega)
 have i:(0:Q)<G (2*D-q):=by (try dsimp[G]);exact_mod_cast (show 0<2*D-q by omega)
 have l:(0:Q)<(s:Q):=by (try dsimp[G]);exact_mod_cast (show 0< s by omega)
 refine ⟨div_pos h g,?_,?_⟩
 . dsimp only[Xq];rw[div_le_div_iff₀ g i];have n:2*mp-q=2*(mp-q)+q:=(by omega);have r:4*D-q=2*(2*D-q)+q:=(by omega);have t:2*D-q<=mp-q:=(by omega);have j:(2*mp-q)*(2*D-q)<=(4*D-q)*(mp-q):=by rw[n,r];nlinarith only[t]
   exact_mod_cast j
 . dsimp only[Xq];rw[div_le_div_iff₀ g (by positivity)];have j:(2*mp-q)*(2*s)<=(4*s+p)*(mp-q):=by
    have n:2*mp-q=2*(mp-q)+q:=(by omega);have r:2*q*s<=p*(mp-q):=by
     have t:2*q*(p+s)<=p*mp:=by rw[<- k];omega
     have v:mp=(mp-q)+q:=(by omega);nlinarith only[t,v]
    rw[n];nlinarith only[r]
   have u:G ((2*mp-q)*(2*s))<=G ((4*s+p)*(mp-q)):=by (try dsimp[G]);exact_mod_cast j
   push_cast at u ⊢;linarith only[u]
lemma Om (D p q s:ℕ) (b:p+q=D) (c:2<=p) (d:1<=q) (e:1<=s) (a:(G (p+1)*G (p+2))*((q:Q)*G (D+p+3))* (4*(D:Q)-(q:Q))^2*(s:Q)*((s:Q)+1)<= (G (D+p+1)*G (q+2))*((p:Q)*G (p-1))* (2*(D:Q)-(q:Q))^2*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1)) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let XD:Q:=G (4*D-q)/G (2*D-q)
 al_p*F*XD^2<=B*be_p:=by
 intro al_p be_p B F XD;have f:(0:Q)<2*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show (0:ℤ)<2*(D:ℤ)-(q:ℤ) by omega)
 have e4:G (4*D-q)=4*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((4*D-q:ℕ):ℤ)=4*(D:ℤ)-(q:ℤ) by omega)
 have e2:G (2*D-q)=2*(D:Q)-(q:Q):=by (try dsimp[G]);exact_mod_cast (show ((2*D-q:ℕ):ℤ)=2*(D:ℤ)-(q:ℤ) by omega)
 have i:(0:Q)<(p:Q):=by (try dsimp[G]);exact_mod_cast (show 0< p by omega)
 have g:(0:Q)<((p:Q)+2*(s:Q))*((s:Q)+1)*(2*(D:Q)-(q:Q))^2:=(by positivity);rw[<- sub_nonneg]
 have h:B*be_p-al_p*F*XD^2=(B*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))^2*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1) -
  (G (p+1)*G (p+2))*F*(4*(D:Q)-(q:Q))^2*(s:Q)*((s:Q)+1)) /
  (((p:Q)+2*(s:Q))*((s:Q)+1)*(2*(D:Q)-(q:Q))^2):=by
  dsimp only[al_p,be_p,XD];rw[e4,e2];push_cast;have j:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have k:(s:Q)+1 ≠ 0:=(by positivity);field_simp[j,k,f.ne']
 rw[h];exact div_nonneg (by linarith only[a]) g.le
lemma On (D p q s:ℕ) (b:p+q=D) (c:2<=p) (_hq1:1<=q) (d:1<=s) (a:(G (p+1)*G (p+2))*((q:Q)*G (D+p+3))* ((s:Q)+1)*(4*(s:Q)+(p:Q))^2 - 4*((G (D+p+1)*G (q+2))*((p:Q)*G (p-1)))* (s:Q)*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1)<=0) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xm:Q:=(4*(s:Q)+(p:Q))/(2*(s:Q))
 al_p*F*Xm^2<=B*be_p:=by
 intro al_p be_p B F Xm;have e:(0:Q)<(s:Q):=by (try dsimp[G]);exact_mod_cast (show 0< s by omega)
 have h:(0:Q)<(p:Q):=(by exact_mod_cast (show 0< p by omega));have f:(0:Q)<4*(s:Q)*((p:Q)+2*(s:Q))*((s:Q)+1):=(by positivity);rw[<- sub_nonneg]
 have g:B*be_p-al_p*F*Xm^2=(4*(B*((p:Q)*G (p-1)))*(s:Q)*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1) -
  (G (p+1)*G (p+2))*F*((s:Q)+1)*(4*(s:Q)+(p:Q))^2) /
  (4*(s:Q)*((p:Q)+2*(s:Q))*((s:Q)+1)):=by
  dsimp only[al_p,be_p,Xm];push_cast;have i:(p:Q)+2*(s:Q) ≠ 0:=(by positivity);have j:(s:Q)+1 ≠ 0:=(by positivity);field_simp[i,j,e.ne'];ring
 rw[g];exact div_nonneg (by linarith only[a]) f.le
lemma U8 (D p q:ℕ) (d:p+q=D) (c:40<=q) (a:q+1<=2*p) (b:p<=4*q-1) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 let xdn:Q:=4*(D:Q)-(q:Q)
 let xdd:Q:=2*(D:Q)-(q:Q)
 let u1:Q:=A*xdn+2*B*xdd
 let u0:Q:=B*xdd*(p:Q)
 let v1:Q:=2*E*xdd+F*xdn
 let v0:Q:=E*((p:Q)+1)*xdd+F*xdn
 let d2:Q:=u1*v1*D2sq-2*xdn*xdd*Tn
 let d1:Q:=(u1*v0+u0*v1)*D2sq-((p:Q)+2)*xdn*xdd*Tn
 let sn:Q:=(p:Q)*(2*(p:Q)+(q:Q))
 let sd:Q:=2*(q:Q)
 (0<=d2)/\(2*d2*(sn/sd)+d1<=0):=by
 intro A B E F D2sq Tn xdn xdd u1 u0 v1 v0 d2 d1 sn sd;set e:ℕ:=q-40;set u:ℕ:=2*p-(q+1);set v:ℕ:=7*q-3 - u;have hL:(u:ℤ)+(v:ℤ)=7*(e:ℤ)+277:=(by omega);have f:(q:Q)=(2*(e:Q)+80)/2:=by
  have:2*(q:Q)=2*(e:Q)+80:=by exact_mod_cast (show 2*(q:ℤ)=2*(e:ℤ)+80 by omega)
  linarith only[this]
 have h:(p:Q)=((e:Q)+(u:Q)+41)/2:=by
  have:2*(p:Q)=(e:Q)+(u:Q)+41:=by exact_mod_cast (show 2*(p:ℤ)=(e:ℤ)+(u:ℤ)+41 by omega)
  linarith only[this]
 have k:(D:Q)=(3*(e:Q)+(u:Q)+121)/2:=by
  have:2*(D:Q)=3*(e:Q)+(u:Q)+121:=by exact_mod_cast (show 2*(D:ℤ)=3*(e:ℤ)+(u:ℤ)+121 by omega)
  linarith only[this]
 have t:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have h1:(0:Q)<(q:Q):=by (try dsimp[G]);exact_mod_cast (show 0< q by omega)
 have l:(0:Q)<7*(e:Q)+277:=by
  have:(0:Q)<=(e:Q):=Nat.cast_nonneg e;linarith only[this]
 have r:0<=d2:=by
  have j:=X8 (e:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL;have g:=R j;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos l 6) (by norm_num:(0:Q)<256));dsimp only[d2,u1,v1,xdn,xdd,D2sq,Tn,A,B,E,F];rw[t];push_cast;rw[f,h,k];exact O g (by push_cast;ring)
 have s:2*d2*(sn/sd)+d1<=0:=by
  have j:=Sf (e:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL;have g:=R j;have i:0< sd:=by dsimp only[sd];positivity
  have w:0<=-(2*d2*(sn/sd)+d1):=by
   refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (pow_pos l 8) (by norm_num:(0:Q)<2048)) i);have x:(7*(e:Q)+277)^8*2048*sd*(-(2*d2*(sn/sd)+d1))=(7*(e:Q)+277)^8*(-(4096*d2*sn+2048*d1*sd)):=by
    field_simp[i.ne'];ring
   rw[x];have y:(7*(e:Q)+277)^8*(-(4096*d2*sn+2048*d1*sd))=(7*(e:Q)+277)^8*(-(4*(256*d2)*(4*sn)+(512*d1)*(4*sd))):=(by ring);rw[y];have h2:2*(q:Q)=2*(e:Q)+80:=(by linarith only[f]);have h3:2*(p:Q)=(e:Q)+(u:Q)+41:=(by linarith only[h]);have h4:2*(D:Q)=3*(e:Q)+(u:Q)+121:=by linarith only[k]
   have m:256*d2=((((e:Q)+(u:Q)+41+2)*((e:Q)+(u:Q)+41+4)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))+2*((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+2)*((2*(e:Q)+80)+4)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80)))*(2*((e:Q)+(u:Q)+41)*((e:Q)+(u:Q)+41-2)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))+(2*(e:Q)+80)*((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+6)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80)))*((3*(e:Q)+(u:Q)+121)+4)^2 -
    2*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))*((3*(e:Q)+(u:Q)+121)+2)^3*((3*(e:Q)+(u:Q)+121)+6)*(((3*(e:Q)+(u:Q)+121)+4)^2-60)):=by
    dsimp only[d2,u1,v1,xdn,xdd,D2sq,Tn,A,B,E,F];rw[t];push_cast;rw[f,h,k];ring
   have n:512*d1=(((((e:Q)+(u:Q)+41+2)*((e:Q)+(u:Q)+41+4)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))+2*((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+2)*((2*(e:Q)+80)+4)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80)))*(((e:Q)+(u:Q)+41)*((e:Q)+(u:Q)+41-2)*((e:Q)+(u:Q)+41+2)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))+2*(2*(e:Q)+80)*((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+6)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80)))+(((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+2)*((2*(e:Q)+80)+4)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))*((e:Q)+(u:Q)+41))*(2*((e:Q)+(u:Q)+41)*((e:Q)+(u:Q)+41-2)*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))+(2*(e:Q)+80)*((3*(e:Q)+(u:Q)+121)+((e:Q)+(u:Q)+41)+6)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))))*((3*(e:Q)+(u:Q)+121)+4)^2 -
    (((e:Q)+(u:Q)+41)+4)*(4*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))*(2*(3*(e:Q)+(u:Q)+121)-(2*(e:Q)+80))*((3*(e:Q)+(u:Q)+121)+2)^3*((3*(e:Q)+(u:Q)+121)+6)*(((3*(e:Q)+(u:Q)+121)+4)^2-60)):=by
    dsimp only[d1,u1,u0,v1,v0,xdn,xdd,D2sq,Tn,A,B,E,F];rw[t];push_cast;rw[f,h,k];ring
   have z:4*sn=((e:Q)+(u:Q)+41)*(2*((e:Q)+(u:Q)+41)+(2*(e:Q)+80)):=by
    dsimp only[sn];rw[f,h];ring
   have h0:4*sd=4*(2*(e:Q)+80):=by dsimp only[sd];rw[f];ring
   rw[m,n,z,h0];exact O g (by push_cast;rfl)
  linarith only[w]
 exact ⟨r,s⟩
lemma U9 (D p q:ℕ) (b:p+q=D) (d:40<=q) (a:q+1<=2*p) (c:p<=4*q-1) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 let xdn:Q:=4*(D:Q)-(q:Q)
 let xdd:Q:=2*(D:Q)-(q:Q)
 let u1:Q:=A*xdn+2*B*xdd
 let u0:Q:=B*xdd*(p:Q)
 let v1:Q:=2*E*xdd+F*xdn
 let v0:Q:=E*((p:Q)+1)*xdd+F*xdn
 let d2:Q:=u1*v1*D2sq-2*xdn*xdd*Tn
 let d1:Q:=(u1*v0+u0*v1)*D2sq-((p:Q)+2)*xdn*xdd*Tn
 let d0:Q:=u0*v0*D2sq-(p:Q)*xdn*xdd*Tn
 let a1:Q:=4*(A+B)
 let a0:Q:=(A+2*B)*(p:Q)
 let b2p:Q:=4*(E+F)
 let b1p:Q:=2*E*((p:Q)+1)+F*((p:Q)+4)
 let b0p:Q:=F*(p:Q)
 let c3:Q:=a1*b2p*D2sq-16*Tn
 let c2:Q:=(a1*b1p+a0*b2p)*D2sq-(12*(p:Q)+16)*Tn
 let c1:Q:=(a1*b0p+a0*b1p)*D2sq-(2*(p:Q)^2+12*(p:Q))*Tn
 let c0:Q:=a0*b0p*D2sq-2*(p:Q)^2*Tn
 let sn:Q:=(p:Q)*(2*(p:Q)+(q:Q))
 let sd:Q:=2*(q:Q)
 (0<=d2*(sn/sd)^2+d1*(sn/sd)+d0)/\
 (0<=c3*sn^3+c2*sn^2*sd+c1*sn*sd^2+c0*sd^3)/\
 ((3*c3*sn+c2*sd)^2<=4*c3*(3*c3*sn^2+2*c2*sn*sd+c1*sd^2)):=by
 intro A B E F D2sq Tn xdn xdd u1 u0 v1 v0 d2 d1 d0 a1 a0 b2p b1p b0p c3 c2 c1 c0 sn sd;set n:ℕ:=q-40;set u:ℕ:=2*p-(q+1);set v:ℕ:=7*q-3 - u;have hL:(u:ℤ)+(v:ℤ)=7*(n:ℤ)+277:=(by omega);have g2:(q:Q)=(2*(n:Q)+80)/2:=by
  have:2*(q:Q)=2*(n:Q)+80:=by exact_mod_cast (show 2*(q:ℤ)=2*(n:ℤ)+80 by omega)
  linarith only[this]
 have g3:(p:Q)=((n:Q)+(u:Q)+41)/2:=by
  have:2*(p:Q)=(n:Q)+(u:Q)+41:=by exact_mod_cast (show 2*(p:ℤ)=(n:ℤ)+(u:ℤ)+41 by omega)
  linarith only[this]
 have g4:(D:Q)=(3*(n:Q)+(u:Q)+121)/2:=by
  have:2*(D:Q)=3*(n:Q)+(u:Q)+121:=by exact_mod_cast (show 2*(D:ℤ)=3*(n:ℤ)+(u:ℤ)+121 by omega)
  linarith only[this]
 have ga:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have hm:(0:Q)<(q:Q):=by (try dsimp[G]);exact_mod_cast (show 0< q by omega)
 have h1:(0:Q)<7*(n:Q)+277:=by
  have:(0:Q)<=(n:Q):=Nat.cast_nonneg n;linarith only[this]
 set h9:ℤ:=2*(n:ℤ)+80;set f:ℤ:=(n:ℤ)+(u:ℤ)+41;set w:ℤ:=3*(n:ℤ)+(u:ℤ)+121;set hn:ℤ:=(f+2)*(f+4);set ho:ℤ:=(w+f+2)*(h9+4);set hp:ℤ:=f*(f-2);set hb:ℤ:=h9*(w+f+6);set e:ℤ:=(w+4)^2;set l:ℤ:=(w+2)^3*(w+6)*(e-60);set hc:ℤ:=hn+ho;set hd:ℤ:=(hn+2*ho)*f;set h2:ℤ:=hp+hb;set h3:ℤ:=2*hp*(f+2)+hb*(f+8);set h4:ℤ:=hb*f;set r:ℤ:=hc*h2*e-l;set ha:ℤ:=(hc*h3+hd*h2)*e-(3*f+8)*l;set he:ℤ:=(8*hc*h4+hd*h3)*e-2*(f^2+12*f)*l;set hq:ℤ:=hd*h4*e-2*f^2*l;set g:ℤ:=f*(2*f+h9);set h:ℤ:=4*h9;have h5:(h9:Q)=2*(q:Q):=by dsimp only[h9];push_cast;linarith only[g2]
 have i:(f:Q)=2*(p:Q):=by dsimp only[f];push_cast;linarith only[g3]
 have h6:(w:Q)=2*(D:Q):=by dsimp only[w];push_cast;linarith only[g4]
 have hx:(hn:Q)=4*A:=by dsimp only[hn,A];push_cast;rw[i];ring
 have hy:(ho:Q)=4*B:=by dsimp only[ho,B];push_cast;rw[h6,i,h5];ring
 have hz:(hp:Q)=4*E:=by dsimp only[hp,E];rw[ga];push_cast;rw[i];ring
 have hf:(hb:Q)=4*F:=by dsimp only[hb,F];push_cast;rw[h5,h6,i];ring
 have j:(e:Q)=4*D2sq:=by dsimp only[e,D2sq];push_cast;rw[h6];ring
 have m:(l:Q)=64*Tn:=by dsimp only[l,Tn];push_cast;rw[h6,j];ring
 have hg:(hc:Q)=a1:=by dsimp only[hc,a1];push_cast;rw[hx,hy];ring
 have hh:(hd:Q)=8*a0:=by dsimp only[hd,a0];push_cast;rw[hx,hy,i];ring
 have hi:(h2:Q)=b2p:=by dsimp only[h2,b2p];push_cast;rw[hz,hf];ring
 have hj:(h3:Q)=8*b1p:=by dsimp only[h3,b1p];push_cast;rw[hz,hf,i];ring
 have hk:(h4:Q)=8*b0p:=by dsimp only[h4,b0p];push_cast;rw[hf,i];ring
 have h7:(r:Q)=4*c3:=by dsimp only[r,c3];push_cast;rw[hg,hi,j,m];ring
 have hl:(ha:Q)=32*c2:=by dsimp only[ha,c2];push_cast;rw[hg,hj,hh,hi,j,i,m];ring
 have g0:(he:Q)=256*c1:=by dsimp only[he,c1];push_cast;rw[hg,hk,hh,hj,j,i,m];ring
 have g5:(hq:Q)=256*c0:=by dsimp only[hq,c0];push_cast;rw[hh,hk,j,i,m];ring
 have x:(g:Q)=4*sn:=by dsimp only[g,sn];push_cast;rw[i,h5];ring
 have y:(h:Q)=4*sd:=by dsimp only[h,sd];push_cast;rw[h5]
 have h8:0<=c3*sn^3+c2*sn^2*sd+c1*sn*sd^2+c0*sd^3:=by
  have z:(0:ℤ)<=(7*(n:ℤ)+277)^10*(64*r*g^3+8*ha*g^2*h+he*g*h^2+hq*h^3):=X9 (n:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL;have k:(0:Q)<=(7*(n:Q)+277)^10*(64*(r:Q)*(g:Q)^3+8*(ha:Q)*(g:Q)^2*(h:Q)+(he:Q)*(g:Q)*(h:Q)^2+(hq:Q)*(h:Q)^3):=(by exact_mod_cast z);rw[h7,hl,g0,g5,x,y]at k;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos h1 10) (by norm_num:(0:Q)<16384));exact O k (by ring)
 have hr:0<=d2*(sn/sd)^2+d1*(sn/sd)+d0:=by
  have s:0< sd:=by dsimp only[sd];linarith only[hm]
  have hs:(0:Q)<(p:Q):=(by exact_mod_cast (show 0< p by omega));have h0:4*(p:Q)*sd^2*(d2*(sn/sd)^2+d1*(sn/sd)+d0)=(2*(D:Q)-(q:Q))*(c3*sn^3+c2*sn^2*sd+c1*sn*sd^2+c0*sd^3):=by
   have ht:4*(p:Q)*sd^2*(d2*(sn/sd)^2+d1*(sn/sd)+d0)=4*(p:Q)*(d2*sn^2+d1*sn*sd+d0*sd^2):=by
    field_simp[s.ne']
   rw[ht];have hD:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast b.symm);have g6:xdn=4*(p:Q)+3*(q:Q):=by dsimp only[xdn];rw[hD];ring
   have g7:xdd=2*(p:Q)+(q:Q):=by dsimp only[xdd];rw[hD];ring
   have hu:2*(D:Q)-(q:Q)=xdd:=rfl;rw[hu];dsimp only[d2,d1,d0,u1,u0,v1,v0,c3,c2,c1,c0,a1,a0,b2p,b1p,b0p,sn,sd];rw[g6,g7];exact K8 A B E F D2sq Tn (p:Q) (q:Q)
  have t:0<=(2*(D:Q)-(q:Q))*(c3*sn^3+c2*sn^2*sd+c1*sn*sd^2+c0*sd^3):=mul_nonneg (by exact_mod_cast (show (0:ℤ)<=2*(D:ℤ)-(q:ℤ) by omega)) h8;rw[<- h0]at t;exact nonneg_of_mul_nonneg_right t (mul_pos (mul_pos (by norm_num) hs) (sq_pos_of_pos s))
 have g1:(3*c3*sn+c2*sd)^2<=4*c3*(3*c3*sn^2+2*c2*sn*sd+c1*sd^2):=by
  set hv:ℤ:=24*r*g+ha*h;set hw:ℤ:=192*r*g^2+16*ha*g*h+he*h^2;have z:(0:ℤ)<=(7*(n:ℤ)+277)^12*(4*r*hw-hv^2):=K1 (n:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL;have k:(0:Q)<=(7*(n:Q)+277)^12*(4*(r:Q)*(hw:Q)-(hv:Q)^2):=by
   exact_mod_cast z
  have g8:(hv:Q)=128*(3*c3*sn+c2*sd):=by dsimp only[hv];push_cast;rw[h7,hl,x,y];ring
  have g9:(hw:Q)=4096*(3*c3*sn^2+2*c2*sn*sd+c1*sd^2):=by
   dsimp only[hw];push_cast;rw[h7,hl,g0,x,y];ring
  rw[h7,g9,g8]at k;rw[<- sub_nonneg];refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos h1 12) (by norm_num:(0:Q)<16384));exact O k (by ring)
 exact ⟨hr,h8,g1⟩
lemma Ua (D p q:ℕ) (d:p+q=D) (c:40<=q) (a:q+1<=2*p) (b:p<=4*q-1) :
 let AF:Q:=(G (p+1)*G (p+2))*((q:Q)*G (D+p+3))
 let BE:Q:=(G (D+p+1)*G (q+2))*((p:Q)*G (p-1))
 let s0:Q:=(p:Q)*(2*(p:Q)+(q:Q))/(2*(q:Q))
 let R8_lb:Q:=(58*((q:Q)+1)-11*(p:Q))/(10*((q:Q)+1))
 let sm:Q:=7/25*((p:Q)^2+(p:Q)-1)/R8_lb+(p:Q)/2-1
 (AF*(s0+1)*(4*s0+(p:Q))^2-4*BE*s0*((p:Q)+2*s0)*((p:Q)+2*s0+1)<=0)/\
 (AF*((4*s0+(p:Q))^2+8*(s0+1)*(4*s0+(p:Q))) -
  4*BE*(12*s0^2+(8*(p:Q)+4)*s0+(p:Q)*((p:Q)+1))<=0)/\
 (AF*(sm+1)*(4*sm+(p:Q))^2-4*BE*sm*((p:Q)+2*sm)*((p:Q)+2*sm+1)<=0):=by
 intro AF BE s0 R8_lb sm;set l:ℕ:=q-40;set u:ℕ:=2*p-(q+1);set v:ℕ:=7*q-3 - u;have hL:(u:ℤ)+(v:ℤ)=7*(l:ℤ)+277:=(by omega);have hh:(q:Q)=(2*(l:Q)+80)/2:=by
  have:2*(q:Q)=2*(l:Q)+80:=by exact_mod_cast (show 2*(q:ℤ)=2*(l:ℤ)+80 by omega)
  linarith only[this]
 have hi:(p:Q)=((l:Q)+(u:Q)+41)/2:=by
  have:2*(p:Q)=(l:Q)+(u:Q)+41:=by exact_mod_cast (show 2*(p:ℤ)=(l:ℤ)+(u:ℤ)+41 by omega)
  linarith only[this]
 have hj:(D:Q)=(3*(l:Q)+(u:Q)+121)/2:=by
  have:2*(D:Q)=3*(l:Q)+(u:Q)+121:=by exact_mod_cast (show 2*(D:ℤ)=3*(l:ℤ)+(u:ℤ)+121 by omega)
  linarith only[this]
 have hk:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have h5:(0:Q)<(q:Q):=by (try dsimp[G]);exact_mod_cast (show 0< q by omega)
 have s:(0:Q)<7*(l:Q)+277:=by
  have:(0:Q)<=(l:Q):=Nat.cast_nonneg l;linarith only[this]
 set f:ℤ:=2*(l:ℤ)+80;set e:ℤ:=(l:ℤ)+(u:ℤ)+41;set h7:ℤ:=3*(l:ℤ)+(u:ℤ)+121;set t:ℤ:=(e+2)*(e+4);set w:ℤ:=(h7+e+2)*(f+4);set x:ℤ:=e*(e-2);set y:ℤ:=f*(h7+e+6);have n:(f:Q)=2*(q:Q):=by dsimp only[f];push_cast;linarith only[hh]
 have k:(e:Q)=2*(p:Q):=by dsimp only[e];push_cast;linarith only[hi]
 have he:(h7:Q)=2*(D:Q):=by dsimp only[h7];push_cast;linarith only[hj]
 have h0:((t*y:ℤ):Q)=16*AF:=by dsimp only[t,y,AF];push_cast;rw[k,n,he];ring
 have h4:((w*x:ℤ):Q)=16*BE:=by dsimp only[w,x,BE];rw[hk];push_cast;rw[k,n,he];ring
 have h1:AF*(s0+1)*(4*s0+(p:Q))^2-4*BE*s0*((p:Q)+2*s0)*((p:Q)+2*s0+1)<=0:=by
  have m:=Uz (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL
  have g:(0:Q)<=(7*(l:Q)+277)^9*(8*((w*x:ℤ):Q)*((e:Q)*(2*(e:Q)+(f:Q)))*((e:Q)*(4*(f:Q))+4*((e:Q)*(2*(e:Q)+(f:Q))))*((e:Q)*(4*(f:Q))+4*((e:Q)*(2*(e:Q)+(f:Q)))+2*(4*(f:Q))) -
   2*((t*y:ℤ):Q)*((e:Q)*(2*(e:Q)+(f:Q))+4*(f:Q))*(8*((e:Q)*(2*(e:Q)+(f:Q)))+(e:Q)*(4*(f:Q)))^2):=by
   have hQ:=R m;dsimp only[t,w,x,y,h7,e,f];exact O hQ (by push_cast;ring)
  rw[h0,h4,k,n]at g;have z:0<=-(AF*(s0+1)*(4*s0+(p:Q))^2-4*BE*s0*((p:Q)+2*s0)*((p:Q)+2*s0+1)):=by
   refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (pow_pos s 9) (by norm_num:(0:Q)<128)) (pow_pos (by linarith only[h5]:(0:Q)<8*(q:Q)) 3));have h8:2*(q:Q) ≠ 0:=(by positivity);exact O g (by dsimp only[s0];field_simp[h8];ring)
  linarith only[z]
 have h2:AF*((4*s0+(p:Q))^2+8*(s0+1)*(4*s0+(p:Q))) -
  4*BE*(12*s0^2+(8*(p:Q)+4)*s0+(p:Q)*((p:Q)+1))<=0:=by
  have m:=U5 (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL
  have g:(0:Q)<=(7*(l:Q)+277)^7*(4*((w*x:ℤ):Q)*(48*((e:Q)*(2*(e:Q)+(f:Q)))^2+(16*(e:Q)+16)*((e:Q)*(2*(e:Q)+(f:Q)))*(4*(f:Q))+(e:Q)*((e:Q)+2)*(4*(f:Q))^2) -
   ((t*y:ℤ):Q)*((8*((e:Q)*(2*(e:Q)+(f:Q)))+(e:Q)*(4*(f:Q)))^2+16*((e:Q)*(2*(e:Q)+(f:Q))+4*(f:Q))*(8*((e:Q)*(2*(e:Q)+(f:Q)))+(e:Q)*(4*(f:Q))))):=by
   have hQ:=R m;dsimp only[t,w,x,y,h7,e,f];exact O hQ (by push_cast;ring)
  rw[h0,h4,k,n]at g
  have z:0<=-(AF*((4*s0+(p:Q))^2+8*(s0+1)*(4*s0+(p:Q))) -
   4*BE*(12*s0^2+(8*(p:Q)+4)*s0+(p:Q)*((p:Q)+1))):=by
   refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (pow_pos s 7) (by norm_num:(0:Q)<64)) (pow_pos (by linarith only[h5]:(0:Q)<8*(q:Q)) 2));have h8:2*(q:Q) ≠ 0:=(by positivity);exact O g (by dsimp only[s0];field_simp[h8];ring)
  linarith only[z]
 have h3:AF*(sm+1)*(4*sm+(p:Q))^2-4*BE*sm*((p:Q)+2*sm)*((p:Q)+2*sm+1)<=0:=by
  set h9:ℤ:=f+2;set ha:ℤ:=58*h9-11*e;set hf:ℤ:=10*h9;set hg:ℤ:=e^2+2*e-4;set i:ℤ:=7*hg*hf+25*(e-4)*ha;set h:ℤ:=100*ha
  have m:(0:ℤ)<=(7*(l:ℤ)+277)^9*(8*(w*x)*i*(e*h+4*i)*(e*h+4*i+2*h) -
   2*(t*y)*(i+h)*(8*i+e*h)^2):=
   H0 (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL
  have g:(0:Q)<=(7*(l:Q)+277)^9*(8*((w*x:ℤ):Q)*(i:Q)*((e:Q)*(h:Q)+4*(i:Q))*((e:Q)*(h:Q)+4*(i:Q)+2*(h:Q)) -
   2*((t*y:ℤ):Q)*((i:Q)+(h:Q))*(8*(i:Q)+(e:Q)*(h:Q))^2):=by
   exact_mod_cast m
  rw[h0,h4,k]at g;have h6:(ha:Q)=2*(58*((q:Q)+1)-11*(p:Q)):=by
   dsimp only[ha,h9];push_cast;rw[n,k];ring
  have hb:(hf:Q)=20*((q:Q)+1):=by dsimp only[hf,h9];push_cast;rw[n];ring
  have hc:(hg:Q)=4*((p:Q)^2+(p:Q)-1):=by dsimp only[hg];push_cast;rw[k];ring
  have r:(0:Q)<58*((q:Q)+1)-11*(p:Q):=by
   exact_mod_cast (show (0:ℤ)<58*((q:ℤ)+1)-11*(p:ℤ) by omega)
  have j:(0:Q)<(h:Q):=by
   dsimp only[h];push_cast;rw[h6];linarith only[r]
  have hd:sm=(i:Q)/(h:Q):=by
   rw[eq_div_iff j.ne'];dsimp only[sm,R8_lb,i,h];push_cast;rw[hc,hb,h6,k];set N:Q:=58*((q:Q)+1)-11*(p:Q);have hl:N ≠ 0:=r.ne';rw[div_div_eq_mul_div];field_simp[hl];ring
  have z:0<=-(AF*(sm+1)*(4*sm+(p:Q))^2-4*BE*sm*((p:Q)+2*sm)*((p:Q)+2*sm+1)):=by
   rw[hd];refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (pow_pos s 9) (by norm_num:(0:Q)<128)) (pow_pos j 3));exact O g (by field_simp[j.ne'];ring)
  linarith only[z]
 exact ⟨h1,h2,h3⟩
lemma Sk (m mp D p q:ℕ) (_hmmp:m<=mp) (f:2*D<=mp) (a:p+q=D) (c:40<=q) (b:q+1<=2*p) (d:p<=4*q-1) (e:1<=m-p) (g:2*q*m< p*mp) :
 let s:ℕ:=m-p
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xq:Q:=G (2*mp-q)/G (mp-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xq)*(be_p+F*Xq):=by
 intro s al_p be_p B F Xq;have h0:21<=p:=(by omega);have hz:61<=D:=(by omega);have hX:=V4 m mp D p q f a (by omega) (by omega) e g;dsimp only at hX;set XD:Q:=G (4*D-q)/G (2*D-q);set Xm:Q:=(4*(s:Q)+(p:Q))/(2*(s:Q));set h:Q:=(58*((q:Q)+1)-11*(p:Q))/(10*((q:Q)+1));set sm:Q:=7/25*((p:Q)^2+(p:Q)-1)/h+(p:Q)/2-1;set i:Q:=(p:Q)*(2*(p:Q)+(q:Q))/(2*(q:Q));have j:0< h:=by
  dsimp only[h];exact div_pos (by exact_mod_cast (show (0:ℤ)<58*((q:ℤ)+1)-11*(p:ℤ) by omega)) (by positivity)
 have h5:h<=7-8/G (D+2)-14/25*(1/((p:Q)^2+(p:Q)-1)) -
  11/20*(G (D+p+2)/G (q+1)+G (q+1)/G (D+p+2)):=by
  have ht:(63:Q)<=G (D+2):=(by exact_mod_cast (show 63<=D+2 by omega));have hu:(41:Q)<=G (q+1):=(by exact_mod_cast (show 41<=q+1 by omega));have k:(21:Q)<=(p:Q):=(by exact_mod_cast h0);have hP:(461:Q)<=(p:Q)^2+(p:Q)-1:=(by nlinarith only[k]);have hv:8/G (D+2)<=8/63:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[ht]
  have hk:14/25*(1/((p:Q)^2+(p:Q)-1))<=14/(25*461):=by
   have:1/((p:Q)^2+(p:Q)-1)<=1/461:=by rw[div_le_div_iff₀ (by linarith only[hP]) (by norm_num)];linarith only[hP]
   linarith only[this]
  have hw:G (q+1)/G (D+p+2)<=1/2:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];have ha:G (2*(q+1))<=G (D+p+2):=by
    exact_mod_cast (show 2*(q+1)<=D+p+2 by omega)
   push_cast at ha ⊢;linarith only[ha]
  have hx:11/(20*G (q+1))<=11/(20*41):=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hu]
  have h6:11/20*(G (D+p+2)/G (q+1))+h=127/20+11/(20*G (q+1)):=by
   have hD:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast a.symm);dsimp only[h];push_cast;rw[hD];have hl:(q:Q)+1 ≠ 0:=(by positivity);field_simp[hl];ring
  linarith only[hv,hk,hw,hx,h6]
 have t:i<=sm:=by
  have h7:h<=29/5:=by
   dsimp only[h];rw[div_le_div_iff₀ (by positivity) (by norm_num)];have hc:(0:Q)<=(p:Q):=(by positivity);linarith only[hc]
  have k:(21:Q)<=(p:Q):=(by exact_mod_cast h0);have u:(40:Q)<=(q:Q):=(by exact_mod_cast c);have h1:((p:Q)^2/(q:Q)+1)*h<=7/25*((p:Q)^2+(p:Q)-1):=by
   have hd:(p:Q)^2/(q:Q)<=(p:Q)^2/40:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only[u]
   have hm:((p:Q)^2/(q:Q)+1)*h<=((p:Q)^2/40+1)*(29/5):=mul_le_mul (by linarith only[hd]) h7 j.le (by positivity);nlinarith only[hm,k]
  have h2:(p:Q)^2/(q:Q)+1<=7/25*((p:Q)^2+(p:Q)-1)/h:=by
   rwa[le_div_iff₀ j]
  have h8:i=(p:Q)^2/(q:Q)+(p:Q)/2:=by
   dsimp only[i];have he:(q:Q) ≠ 0:=(by positivity);field_simp[he]
  dsimp only[sm];linarith only[h2,h8]
 by_cases hs_sm:sm<=(s:Q)
 . have hy:2<=s:=by
    have h3:(2:Q)<=i:=by
     dsimp only[i];rw[le_div_iff₀ (by positivity)];have k:(21:Q)<=(p:Q):=(by exact_mod_cast h0);have u:(40:Q)<=(q:Q):=(by exact_mod_cast c);nlinarith only[k,u]
    have:(2:Q)<=(s:Q):=le_trans h3 (le_trans t hs_sm)
    exact_mod_cast this
   exact Iy p q D s Xq h (by omega) a (by omega) (by omega) hy hX.1 j h5 hs_sm
 . push Not at hs_sm;have h4:=U8 D p q a c b d;have y:=U9 D p q a c b d;have n:=Ua D p q a c b d;dsimp only at h4 y n
   by_cases hs_s0:(s:Q)<=i
   ·
    have h9:(G (p+1)*G (p+2))*((q:Q)*G (D+p+3))*(4*(D:Q)-(q:Q))^2*i*(i+1)<=(G (D+p+1)*G (q+2))*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))^2*((p:Q)+2*i)*((p:Q)+2*i+1):=by
     have hD:(D:Q)=(p:Q)+(q:Q):=by (try dsimp[G]);exact_mod_cast a.symm
     have he:(q:Q) ≠ 0:=(by positivity);have g0:(p:Q) ≠ 0:=by exact_mod_cast (show p ≠ 0 by omega)
     have hn:(2*(D:Q)-(q:Q))^2*((G (p+1)*G (p+2))*((q:Q)*G (D+p+3))*(i+1)*(4*i+(p:Q))^2 -
      4*((G (D+p+1)*G (q+2))*((p:Q)*G (p-1)))*i*((p:Q)+2*i)*((p:Q)+2*i+1))=
      4*i*((G (p+1)*G (p+2))*((q:Q)*G (D+p+3))*(4*(D:Q)-(q:Q))^2*i*(i+1) -
       (G (D+p+1)*G (q+2))*((p:Q)*G (p-1))*
       (2*(D:Q)-(q:Q))^2*((p:Q)+2*i)*((p:Q)+2*i+1)):=by
      dsimp only[i];rw[hD];field_simp[he];ring
     have ho:(0:Q)<(2*(D:Q)-(q:Q))^2:=by
      have:(0:Q)<2*(D:Q)-(q:Q):=by exact_mod_cast (show (0:ℤ)<2*(D:ℤ)-(q:ℤ) by omega)
      positivity
     have hq:0< i:=by dsimp only[i];positivity
     have hb:(2*(D:Q)-(q:Q))^2*((G (p+1)*G (p+2))*((q:Q)*G (D+p+3))*(i+1)*(4*i+(p:Q))^2 -
      4*((G (D+p+1)*G (q+2))*((p:Q)*G (p-1)))*i*((p:Q)+2*i)*((p:Q)+2*i+1))<=0:=
      mul_nonpos_of_nonneg_of_nonpos ho.le n.1
     rw[hn]at hb
     have hr:0<=(4*i)*-((G (p+1)*G (p+2))*((q:Q)*G (D+p+3))*(4*(D:Q)-(q:Q))^2*i*(i+1) -
      (G (D+p+1)*G (q+2))*((p:Q)*G (p-1))*
      (2*(D:Q)-(q:Q))^2*((p:Q)+2*i)*((p:Q)+2*i+1)):=by linarith only[hb]
     have hf:=nonneg_of_mul_nonneg_right hr (by positivity);linarith only[hf]
    have hg:=Hr (hp:=by exact_mod_cast (show 1<=p by omega)) (by positivity)
     (by exact_mod_cast (show 0< s by omega)) hs_s0 h9
    have v:=Om D p q s a (by omega) (by omega) e hg;have l:0<=al_p:=by dsimp only[al_p];positivity
    have w:0<=F:=by dsimp only[F];positivity
    have x:=Gn l w hX.1 hX.2.1 v;have hh:=Iw h4.1 hs_s0 y.1 h4.2;exact le_trans (Ok D p q s a (by omega) (by omega) e hh) x
   ·
    push Not at hs_s0;have hi:=Jc (by exact_mod_cast (show 1<=p by omega)) (by positivity)
     (by dsimp only[i];positivity) hs_s0.le hs_sm.le n.1 n.2.1 n.2.2
    have v:=On D p q s a (by omega) (by omega) e hi;have l:0<=al_p:=by dsimp only[al_p];positivity
    have w:0<=F:=by dsimp only[F];positivity
    have x:=Gn l w hX.1 hX.2.2 v;have hs:=Sj D p q a (by omega) (by omega);dsimp only at hs;have r:(0:Q)<2*(q:Q):=(by positivity);have z:(p:Q)*(2*(p:Q)+(q:Q))<=(s:Q)*(2*(q:Q)):=by
     exact (div_le_iff₀ r).mp hs_s0.le
    have hj:=Iz r hs z y.2.1 y.2.2;exact le_trans (Ol D p q s a (by omega) (by omega) e hj) x
lemma Sl (D p q:ℕ) (d:p+q=D) (c:21<=p) (f:2*p<=q) (e:500*q<42*p*p+667*p-1042) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let AF:Q:=A*F
 let BE:Q:=B*E
 let a:Q:=(2*(q:Q)-(p:Q)+1)/3
 let b:Q:=(84*(p:Q)^2+834*(p:Q)-1584)/1500
 (0<=-(AF*(a+1)*(4*a+(p:Q))^2-4*BE*a*((p:Q)+2*a)*((p:Q)+2*a+1)))/\
 (0<=-(AF*(b+1)*(4*b+(p:Q))^2-4*BE*b*((p:Q)+2*b)*((p:Q)+2*b+1)))/\
 (0<=3*(-(AF*(a+1)*(4*a+(p:Q))^2-4*BE*a*((p:Q)+2*a)*((p:Q)+2*a+1)))+(b-a)*(-(AF*((4*a+(p:Q))^2+8*(a+1)*(4*a+(p:Q))) -
  4*BE*(12*a^2+(8*(p:Q)+4)*a+(p:Q)*((p:Q)+1)))))/\
 (0<=3*(-(AF*(b+1)*(4*b+(p:Q))^2-4*BE*b*((p:Q)+2*b)*((p:Q)+2*b+1))) -
  (b-a)*(-(AF*((4*b+(p:Q))^2+8*(b+1)*(4*b+(p:Q))) -
   4*BE*(12*b^2+(8*(p:Q)+4)*b+(p:Q)*((p:Q)+1))))):=by
 intro A B E F AF BE a b;set l:ℕ:=p-21;set u:ℕ:=500*q-1000*p;set j:ℕ:=42*p*p-333*p-1042;have y:u<=j:=by
  dsimp only[u,j];have h1:1000*p+1042<=42*p*p+667*p:=(by nlinarith only[c]);omega
 set v:ℕ:=j-u;have x:(u:ℤ)+(v:ℤ)=42*((l:ℤ)+21)^2-333*((l:ℤ)+21)-1042:=by
  have h1:333*p+1042<=42*p*p:=(by nlinarith only[c]);have h0:j+333*p+1042=42*p*p:=by dsimp only[j];omega
  have h2:(j:ℤ)=42*(p:ℤ)*(p:ℤ)-333*(p:ℤ)-1042:=by
   have hc:=congrArg (fun z:ℕ=>(z:ℤ)) h0;push_cast at hc;linarith only[hc]
  have h3:(p:ℤ)=(l:ℤ)+21:=(by omega);have h4:(u:ℤ)+(v:ℤ)=(j:ℤ):=by dsimp only[v];omega
  rw[h4,h2,h3];ring
 have i:(0:Q)<42*((l:Q)+21)^2-333*((l:Q)+21)-1042:=by
  have r:(0:Q)<=(l:Q):=Nat.cast_nonneg l;nlinarith only[r]
 have k:(p:Q)=(l:Q)+21:=(by exact_mod_cast (show (p:ℤ)=(l:ℤ)+21 by omega));have m:(q:Q)=(1000*((l:Q)+21)+(u:Q))/500:=by
  have:500*(q:Q)=1000*(p:Q)+(u:Q):=by exact_mod_cast (show 500*(q:ℤ)=1000*(p:ℤ)+(u:ℤ) by omega)
  rw[k]at this;linarith only[this]
 have n:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast d.symm);have s:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have h5:0<=-(AF*(a+1)*(4*a+(p:Q))^2-4*BE*a*((p:Q)+2*a)*((p:Q)+2*a+1)):=by
  have h:=Kp (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) x;have g:=R h;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos i 5) (by norm_num:(0:Q)<250000*1500^3));dsimp only[AF,BE,A,B,E,F,a];rw[s];push_cast;rw[n,m,k];exact O g (by push_cast;ring)
 have h6:0<=-(AF*(b+1)*(4*b+(p:Q))^2-4*BE*b*((p:Q)+2*b)*((p:Q)+2*b+1)):=by
  have h:=Kq (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) x;have g:=R h;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos i 2) (by norm_num:(0:Q)<250000*1500^3));dsimp only[AF,BE,A,B,E,F,b];rw[s];push_cast;rw[n,m,k];exact O g (by push_cast;ring)
 have t:0<=3*(-(AF*(a+1)*(4*a+(p:Q))^2-4*BE*a*((p:Q)+2*a)*((p:Q)+2*a+1)))+(b-a)*(-(AF*((4*a+(p:Q))^2+8*(a+1)*(4*a+(p:Q))) -
  4*BE*(12*a^2+(8*(p:Q)+4)*a+(p:Q)*((p:Q)+1)))):=by
  have h:=K2 (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) x;have g:=R h;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos i 4) (by norm_num:(0:Q)<250000*1500^3));dsimp only[AF,BE,A,B,E,F,a,b];rw[s];push_cast;rw[n,m,k];exact O g (by push_cast;ring)
 have w:0<=3*(-(AF*(b+1)*(4*b+(p:Q))^2-4*BE*b*((p:Q)+2*b)*((p:Q)+2*b+1))) -
  (b-a)*(-(AF*((4*b+(p:Q))^2+8*(b+1)*(4*b+(p:Q))) -
   4*BE*(12*b^2+(8*(p:Q)+4)*b+(p:Q)*((p:Q)+1)))):=by
  have h:=K3 (l:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) x;have g:=R h;refine nonneg_of_mul_nonneg_right ?_ (mul_pos (pow_pos i 3) (by norm_num:(0:Q)<250000*1500^3));dsimp only[AF,BE,A,B,E,F,a,b];rw[s];push_cast;rw[n,m,k];exact O g (by push_cast;ring)
 exact ⟨h5,h6,t,w⟩
lemma Sm (D p q:ℕ) (b:p+q=D) (a:21<=p) (d:2*p<=q) (c:500*q<42*p*p+667*p-1042) :
 let A:Q:=G (p+1)*G (p+2)
 let B:Q:=G (D+p+1)*G (q+2)
 let E:Q:=(p:Q)*G (p-1)
 let F:Q:=(q:Q)*G (D+p+3)
 let D2sq:Q:=((D:Q)+2)^2
 let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(D2sq-15)
 let a1:Q:=4*(A+B)
 let a0:Q:=(A+2*B)*(p:Q)
 let b2p:Q:=4*(E+F)
 let b1p:Q:=2*E*((p:Q)+1)+F*((p:Q)+4)
 let b0p:Q:=F*(p:Q)
 let c3:Q:=a1*b2p*D2sq-16*Tn
 let c2:Q:=(a1*b1p+a0*b2p)*D2sq-(12*(p:Q)+16)*Tn
 let c1:Q:=(a1*b0p+a0*b1p)*D2sq-(2*(p:Q)^2+12*(p:Q))*Tn
 let c0:Q:=a0*b0p*D2sq-2*(p:Q)^2*Tn
 (0<=c3*(2*(q:Q)-(p:Q)+1)^3+c2*(2*(q:Q)-(p:Q)+1)^2*3+c1*(2*(q:Q)-(p:Q)+1)*3^2+c0*3^3)/\
 ((3*c3*(2*(q:Q)-(p:Q)+1)+c2*3)^2<=4*c3*(3*c3*(2*(q:Q)-(p:Q)+1)^2+2*c2*(2*(q:Q)-(p:Q)+1)*3+c1*3^2)):=by
 intro A B E F D2sq Tn a1 a0 b2p b1p b0p c3 c2 c1 c0;set k:ℕ:=p-21;set u:ℕ:=500*q-1000*p;set i:ℕ:=42*p*p-333*p-1042;have g7:u<=i:=by
  dsimp only[u,i];have h1:1000*p+1042<=42*p*p+667*p:=(by nlinarith only[a]);omega
 set v:ℕ:=i-u;have hL:(u:ℤ)+(v:ℤ)=42*((k:ℤ)+21)^2-333*((k:ℤ)+21)-1042:=by
  have h1:333*p+1042<=42*p*p:=(by nlinarith only[a]);have g8:i+333*p+1042=42*p*p:=by dsimp only[i];omega
  have h2:(i:ℤ)=42*(p:ℤ)*(p:ℤ)-333*(p:ℤ)-1042:=by
   have hc:=congrArg (fun z:ℕ=>(z:ℤ)) g8;push_cast at hc;linarith only[hc]
  have h3:(p:ℤ)=(k:ℤ)+21:=(by omega);have h4:(u:ℤ)+(v:ℤ)=(i:ℤ):=by dsimp only[v];omega
  rw[h4,h2,h3];ring
 have hb:(0:Q)<42*((k:Q)+21)^2-333*((k:Q)+21)-1042:=by
  have hv:(0:Q)<=(k:Q):=Nat.cast_nonneg k;nlinarith only[hv]
 have hw:(p:Q)=(k:Q)+21:=(by exact_mod_cast (show (p:ℤ)=(k:ℤ)+21 by omega));have g2:(q:Q)=(1000*((k:Q)+21)+(u:Q))/500:=by
  have:500*(q:Q)=1000*(p:Q)+(u:Q):=by exact_mod_cast (show 500*(q:ℤ)=1000*(p:ℤ)+(u:ℤ) by omega)
  rw[hw]at this;linarith only[this]
 have g3:(D:Q)=(p:Q)+(q:Q):=(by exact_mod_cast b.symm);have g9:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 set r:ℤ:=(k:ℤ)+21;set y:ℤ:=1000*r+(u:ℤ);set h0:ℤ:=500*r;set s:ℤ:=h0+y;set hi:ℤ:=250000*((r+1)*(r+2));set hj:ℤ:=(s+h0+500)*(y+1000);set hk:ℤ:=250000*(r*(r-1));set h7:ℤ:=y*(s+h0+1500);set f:ℤ:=(s+1000)^2;set h5:ℤ:=(s+500)^3*(s+1500)*(f-3750000);set h8:ℤ:=4*(hi+hj);set h9:ℤ:=(hi+2*hj)*r;set l:ℤ:=4*(hk+h7);set m:ℤ:=2*hk*(r+1)+h7*(r+4);set n:ℤ:=h7*r;set h:ℤ:=h8*l*f-16*h5;set t:ℤ:=(h8*m+h9*l)*f-(12*r+16)*h5;set h6:ℤ:=(h8*n+h9*m)*f-(2*r^2+12*r)*h5;set hl:ℤ:=h9*n*f-2*r^2*h5;set e:ℤ:=2*y-h0+500;have w:(r:Q)=(p:Q):=by dsimp only[r];push_cast;linarith only[hw]
 have hd:(y:Q)=500*(q:Q):=by dsimp only[y,r];push_cast;linarith only[g2]
 have he:(h0:Q)=500*(p:Q):=by dsimp only[h0];push_cast;rw[w]
 have hf:(s:Q)=500*(D:Q):=by dsimp only[s];push_cast;rw[he,hd,g3];ring
 have hx:(hi:Q)=250000*A:=by dsimp only[hi,A];push_cast;rw[w]
 have hy:(hj:Q)=250000*B:=by dsimp only[hj,B];push_cast;rw[hf,he,hd];ring
 have hz:(hk:Q)=250000*E:=by dsimp only[hk,E];rw[g9];push_cast;rw[w]
 have ho:(h7:Q)=250000*F:=by dsimp only[h7,F];push_cast;rw[hd,hf,he];ring
 have g:(f:Q)=250000*D2sq:=by dsimp only[f,D2sq];push_cast;rw[hf];ring
 have hg:(h5:Q)=500^6*Tn:=by dsimp only[h5,Tn];push_cast;rw[hf,g];ring
 have hp:(h8:Q)=250000*a1:=by dsimp only[h8,a1];push_cast;rw[hx,hy];ring
 have hq:(h9:Q)=250000*a0:=by dsimp only[h9,a0];push_cast;rw[hx,hy,w];ring
 have hr:(l:Q)=250000*b2p:=by dsimp only[l,b2p];push_cast;rw[hz,ho];ring
 have hs:(m:Q)=250000*b1p:=by dsimp only[m,b1p];push_cast;rw[hz,ho,w];ring
 have ht:(n:Q)=250000*b0p:=by dsimp only[n,b0p];push_cast;rw[ho,w];ring
 have hh:(h:Q)=500^6*c3:=by dsimp only[h,c3];push_cast;rw[hp,hr,g,hg];ring
 have hu:(t:Q)=500^6*c2:=by dsimp only[t,c2];push_cast;rw[hp,hs,hq,hr,g,w,hg];ring
 have g0:(h6:Q)=500^6*c1:=by dsimp only[h6,c1];push_cast;rw[hp,ht,hq,hs,g,w,hg];ring
 have g4:(hl:Q)=500^6*c0:=by dsimp only[hl,c0];push_cast;rw[hq,ht,g,w,hg];ring
 have j:(e:Q)=500*(2*(q:Q)-(p:Q)+1):=by dsimp only[e];push_cast;rw[hd,he];ring
 have ga:0<=c3*(2*(q:Q)-(p:Q)+1)^3+c2*(2*(q:Q)-(p:Q)+1)^2*3+c1*(2*(q:Q)-(p:Q)+1)*3^2+c0*3^3:=by
  have ha:(0:ℤ)<=(42*((k:ℤ)+21)^2-333*((k:ℤ)+21)-1042)^7*(h*e^3+t*e^2*1500+h6*e*2250000+hl*3375000000):=Kr (k:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL
   r y h0 s hi hj hk h7 f h5 h8 h9 l m n h t h6 hl e
   rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have x:(0:Q)<=(42*((k:Q)+21)^2-333*((k:Q)+21)-1042)^7*((h:Q)*(e:Q)^3+(t:Q)*(e:Q)^2*1500+(h6:Q)*(e:Q)*2250000+(hl:Q)*3375000000):=(by exact_mod_cast ha);have hcertQ':(0:Q)<=(h:Q)*(e:Q)^3+(t:Q)*(e:Q)^2*1500+(h6:Q)*(e:Q)*2250000+(hl:Q)*3375000000:=nonneg_of_mul_nonneg_right x (pow_pos hb 7);rw[hh,hu,g0,g4,j]at hcertQ';refine nonneg_of_mul_nonneg_right ?_ (pow_pos (by norm_num:(0:Q)<500) 9);exact O hcertQ' (by ring)
 have g1:(3*c3*(2*(q:Q)-(p:Q)+1)+c2*3)^2<=4*c3*(3*c3*(2*(q:Q)-(p:Q)+1)^2+2*c2*(2*(q:Q)-(p:Q)+1)*3+c1*3^2):=by
  set hm:ℤ:=3*h*e+t*1500;set hn:ℤ:=3*h*e^2+2*t*e*1500+h6*2250000;have ha:(0:ℤ)<=(42*((k:ℤ)+21)^2-333*((k:ℤ)+21)-1042)^10*(4*h*hn-hm^2):=Hf (k:ℤ) (u:ℤ) (v:ℤ) (by omega) (by omega) (by omega) hL
   r y h0 s hi hj hk h7 f h5 h8 h9 l m n h t h6 e hm hn
   rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have x:(0:Q)<=(42*((k:Q)+21)^2-333*((k:Q)+21)-1042)^10*(4*(h:Q)*(hn:Q)-(hm:Q)^2):=(by exact_mod_cast ha);have hcertQ':(0:Q)<=4*(h:Q)*(hn:Q)-(hm:Q)^2:=nonneg_of_mul_nonneg_right x (pow_pos hb 10);have g5:(hm:Q)=500^7*(3*c3*(2*(q:Q)-(p:Q)+1)+c2*3):=by
   dsimp only[hm];push_cast;rw[hh,hu,j];ring
  have g6:(hn:Q)=500^8*(3*c3*(2*(q:Q)-(p:Q)+1)^2+2*c2*(2*(q:Q)-(p:Q)+1)*3+c1*3^2):=by
   dsimp only[hn];push_cast;rw[hh,hu,g0,j];ring
  rw[hh,g6,g5]at hcertQ';rw[<- sub_nonneg];refine nonneg_of_mul_nonneg_right ?_ (pow_pos (by norm_num:(0:Q)<500) 14);exact O hcertQ' (by ring)
 exact ⟨ga,g1⟩
lemma Sn (D p q s:ℕ)(b a:ℤ) (f:p+q=D) (h:2<=p) (i:1<=q) (j:1<=s) (c:(0:Q)<(a:Q)) (d:(b:Q)<=(s:Q)*(a:Q)) (g :
 let DZ:ℤ:=(p:ℤ)+(q:ℤ)
 let AZ:ℤ:=((p:ℤ)+1)*((p:ℤ)+2)
 let BZ:ℤ:=(DZ+1+(p:ℤ))*((q:ℤ)+2)
 let EZ:ℤ:=(p:ℤ)*((p:ℤ)-1)
 let FZ:ℤ:=(q:ℤ)*(DZ+3+(p:ℤ))
 let D2sqZ:ℤ:=(DZ+2)*(DZ+2)
 let TnZ:ℤ:=(DZ+1)*(DZ+1)*(DZ+1)*(DZ+3)*(D2sqZ-15)
 let a1Z:ℤ:=4*(AZ+BZ)
 let a0Z:ℤ:=(AZ+2*BZ)*(p:ℤ)
 let b2pZ:ℤ:=4*(EZ+FZ)
 let b1pZ:ℤ:=2*EZ*((p:ℤ)+1)+FZ*((p:ℤ)+4)
 let b0pZ:ℤ:=FZ*(p:ℤ)
 let c3Z:ℤ:=a1Z*b2pZ*D2sqZ-16*TnZ
 let c2Z:ℤ:=(a1Z*b1pZ+a0Z*b2pZ)*D2sqZ-2*(6*(p:ℤ)+8)*TnZ
 let c1Z:ℤ:=(a1Z*b0pZ+a0Z*b1pZ)*D2sqZ-2*((p:ℤ)*(p:ℤ)+6*(p:ℤ))*TnZ
 let c0Z:ℤ:=a0Z*b0pZ*D2sqZ-2*(p:ℤ)*(p:ℤ)*TnZ
 0<=c3Z*b*b*b+c2Z*b*b*a+c1Z*b*a*a+c0Z*a*a*a)
 (e :
  let DZ:ℤ:=(p:ℤ)+(q:ℤ)
  let AZ:ℤ:=((p:ℤ)+1)*((p:ℤ)+2)
  let BZ:ℤ:=(DZ+1+(p:ℤ))*((q:ℤ)+2)
  let EZ:ℤ:=(p:ℤ)*((p:ℤ)-1)
  let FZ:ℤ:=(q:ℤ)*(DZ+3+(p:ℤ))
  let D2sqZ:ℤ:=(DZ+2)*(DZ+2)
  let TnZ:ℤ:=(DZ+1)*(DZ+1)*(DZ+1)*(DZ+3)*(D2sqZ-15)
  let a1Z:ℤ:=4*(AZ+BZ)
  let a0Z:ℤ:=(AZ+2*BZ)*(p:ℤ)
  let b2pZ:ℤ:=4*(EZ+FZ)
  let b1pZ:ℤ:=2*EZ*((p:ℤ)+1)+FZ*((p:ℤ)+4)
  let b0pZ:ℤ:=FZ*(p:ℤ)
  let c3Z:ℤ:=a1Z*b2pZ*D2sqZ-16*TnZ
  let c2Z:ℤ:=(a1Z*b1pZ+a0Z*b2pZ)*D2sqZ-2*(6*(p:ℤ)+8)*TnZ
  let c1Z:ℤ:=(a1Z*b0pZ+a0Z*b1pZ)*D2sqZ-2*((p:ℤ)*(p:ℤ)+6*(p:ℤ))*TnZ
  (3*c3Z*b+c2Z*a)*(3*c3Z*b+c2Z*a)<=4*c3Z*(3*c3Z*b*b+2*c2Z*b*a+c1Z*a*a)) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xm:Q:=(4*(s:Q)+(p:Q))/(2*(s:Q))
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xm)*(be_p+F*Xm):=by
 intro al_p be_p B F Xm;set DZ:ℤ:=(p:ℤ)+(q:ℤ);set AZ:ℤ:=((p:ℤ)+1)*((p:ℤ)+2);set BZ:ℤ:=(DZ+1+(p:ℤ))*((q:ℤ)+2);set EZ:ℤ:=(p:ℤ)*((p:ℤ)-1);set FZ:ℤ:=(q:ℤ)*(DZ+3+(p:ℤ));set D2sqZ:ℤ:=(DZ+2)*(DZ+2);set TnZ:ℤ:=(DZ+1)*(DZ+1)*(DZ+1)*(DZ+3)*(D2sqZ-15);set a1Z:ℤ:=4*(AZ+BZ);set a0Z:ℤ:=(AZ+2*BZ)*(p:ℤ);set b2pZ:ℤ:=4*(EZ+FZ);set b1pZ:ℤ:=2*EZ*((p:ℤ)+1)+FZ*((p:ℤ)+4);set b0pZ:ℤ:=FZ*(p:ℤ);set c3Z:ℤ:=a1Z*b2pZ*D2sqZ-16*TnZ;set c2Z:ℤ:=(a1Z*b1pZ+a0Z*b2pZ)*D2sqZ-2*(6*(p:ℤ)+8)*TnZ;set c1Z:ℤ:=(a1Z*b0pZ+a0Z*b1pZ)*D2sqZ-2*((p:ℤ)*(p:ℤ)+6*(p:ℤ))*TnZ;set c0Z:ℤ:=a0Z*b0pZ*D2sqZ-2*(p:ℤ)*(p:ℤ)*TnZ;set A:Q:=G (p+1)*G (p+2);set E:Q:=(p:Q)*G (p-1);set l:Q:=((D:Q)+2)^2;set Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(l-15);set z:Q:=4*(A+B)*(4*(E+F))*l-16*Tn;set c2:Q:=(4*(A+B)*(2*E*((p:Q)+1)+F*((p:Q)+4))+(A+2*B)*(p:Q)*(4*(E+F)))*l-(12*(p:Q)+16)*Tn;set c1:Q:=(4*(A+B)*(F*(p:Q))+(A+2*B)*(p:Q)*(2*E*((p:Q)+1)+F*((p:Q)+4)))*l-(2*(p:Q)^2+12*(p:Q))*Tn;set c0:Q:=(A+2*B)*(p:Q)*(F*(p:Q))*l-2*(p:Q)^2*Tn;have y:(DZ:Q)=(D:Q):=by dsimp only[DZ];exact_mod_cast f
 have hb:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have h6:(AZ:Q)=A:=by dsimp only[AZ,A];push_cast;ring
 have h7:(BZ:Q)=B:=by dsimp only[BZ,B];push_cast;rw[y];ring
 have h8:(EZ:Q)=E:=by dsimp only[EZ,E];rw[hb];push_cast;ring
 have h3:(FZ:Q)=F:=by dsimp only[FZ,F];push_cast;rw[y];ring
 have k:(D2sqZ:Q)=l:=by dsimp only[D2sqZ,l];push_cast;rw[y];ring
 have m:(TnZ:Q)=Tn:=by dsimp only[TnZ,Tn];push_cast;rw[y,k];ring
 have n:(a1Z:Q)=4*(A+B):=by
  dsimp only[a1Z];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,h6,h7]
 have r:(a0Z:Q)=(A+2*B)*(p:Q):=by
  dsimp only[a0Z];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,h6,h7]
 have t:(b2pZ:Q)=4*(E+F):=by
  dsimp only[b2pZ];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,h8,h3]
 have u:(b1pZ:Q)=2*E*((p:Q)+1)+F*((p:Q)+4):=by
  dsimp only[b1pZ];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,h8,h3]
 have v:(b0pZ:Q)=F*(p:Q):=by
  dsimp only[b0pZ];simp only[Int.cast_mul,Int.cast_natCast,h3]
 have h0:(c3Z:Q)=z:=by
  dsimp only[c3Z,z];simp only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat,n,t,k,m]
 have h1:(c2Z:Q)=c2:=by
  dsimp only[c2Z,c2];simp only[Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,n,u,r,t,k,m];rw[show (2:Q)*(6*(p:Q)+8)=12*(p:Q)+16 by ring]
 have h2:(c1Z:Q)=c1:=by
  dsimp only[c1Z,c1];simp only[Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,n,v,r,u,k,m];rw[show (2:Q)*((p:Q)*(p:Q)+6*(p:Q))=2*(p:Q)^2+12*(p:Q) by ring]
 have h9:(c0Z:Q)=c0:=by
  dsimp only[c0Z,c0];simp only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,r,v,k,m];rw[show (2:Q)*(p:Q)*(p:Q)=2*(p:Q)^2 by ring]
 have w:=Sj D p q f h i;dsimp only at w;have h4:0<=z*(b:Q)^3+c2*(b:Q)^2*(a:Q)+c1*(b:Q)*(a:Q)^2+c0*(a:Q)^3:=by
  have hQ:(0:Q)<=((c3Z*b*b*b+c2Z*b*b*a+c1Z*b*a*a+c0Z*a*a*a:ℤ):Q):=R g;push_cast at hQ;rw[h0,h1,h2,h9]at hQ;exact O hQ (Y6 z c2 c1 c0 (b:Q) (a:Q))
 have x:(3*z*(b:Q)+c2*(a:Q))^2<=4*z*(3*z*(b:Q)^2+2*c2*(b:Q)*(a:Q)+c1*(a:Q)^2):=by
  have hQ:(((3*c3Z*b+c2Z*a)*(3*c3Z*b+c2Z*a):ℤ):Q)<=((4*c3Z*(3*c3Z*b*b+2*c2Z*b*a+c1Z*a*a):ℤ):Q):=Si e;push_cast at hQ;rw[h0,h1,h2]at hQ;have ha:=Yp z c2 c1 (b:Q) (a:Q);rwa[ha.1,ha.2]at hQ
 have h5:=Iz c w d h4 x;exact Ol D p q s f h i j h5
lemma So (D p q s:ℕ)(k w l m n e h b c a:ℤ) (x:p+q=D) (y:2<=p) (z:1<=q) (h1:1<=s) (r:(k:Q)=(D:Q)) (h2:(w:Q)=G (p+1)*G (p+2)) (t:(l:Q)=G (D+p+1)*G (q+2)) (u:(m:Q)=(p:Q)*G (p-1)) (v:(n:Q)=(q:Q)*G (D+p+3)) (f:(e:Q)=((D:Q)+2)^2) (j:(h:Q)=((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)) (d:(0:ℤ)< a) (g:b<=(s:ℤ)) (i:(s:Q)<=(c:Q)/(a:Q)) (h3 :
 let xdnZ:ℤ:=4*k-(q:ℤ)
 let xddZ:ℤ:=2*k-(q:ℤ)
 let u1Z:ℤ:=w*xdnZ+2*l*xddZ
 let u0Z:ℤ:=l*xddZ*(p:ℤ)
 let v1Z:ℤ:=2*m*xddZ+n*xdnZ
 let v0Z:ℤ:=m*((p:ℤ)+1)*xddZ+n*xdnZ
 let d2Z:ℤ:=u1Z*v1Z*e-2*xdnZ*xddZ*h
 let d1Z:ℤ:=(u1Z*v0Z+u0Z*v1Z)*e-((p:ℤ)+2)*xdnZ*xddZ*h
 let d0Z:ℤ:=u0Z*v0Z*e-(p:ℤ)*xdnZ*xddZ*h
 (((0< d2Z/\0<=d2Z*b*b+d1Z*b+d0Z)/\0<=d2Z*c*c+d1Z*c*a+d0Z*a*a)/\((0<=2*d2Z*b+d1Z\/2*d2Z*c+d1Z*a<=0)\/d1Z*d1Z<=4*d2Z*d0Z))) :
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let XD:Q:=G (4*D-q)/G (2*D-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/XD)*(be_p+F*XD):=by
 intro al_p be_p B F XD
 rcases h3 with ⟨⟨⟨hd2_Z,hQa_Z⟩,hQb_Z⟩,hmid_Z⟩
 set xdnZ:ℤ:=4*k-(q:ℤ);set xddZ:ℤ:=2*k-(q:ℤ);set u1Z:ℤ:=w*xdnZ+2*l*xddZ;set u0Z:ℤ:=l*xddZ*(p:ℤ);set v1Z:ℤ:=2*m*xddZ+n*xdnZ;set v0Z:ℤ:=m*((p:ℤ)+1)*xddZ+n*xdnZ;set d2Z:ℤ:=u1Z*v1Z*e-2*xdnZ*xddZ*h;set d1Z:ℤ:=(u1Z*v0Z+u0Z*v1Z)*e-((p:ℤ)+2)*xdnZ*xddZ*h;set d0Z:ℤ:=u0Z*v0Z*e-(p:ℤ)*xdnZ*xddZ*h;set h8:Q:=4*(D:Q)-(q:Q);set h7:Q:=2*(D:Q)-(q:Q);set u1:Q:=G (p+1)*G (p+2)*h8+2*B*h7;set u0:Q:=B*h7*(p:Q);set v1:Q:=2*((p:Q)*G (p-1))*h7+F*h8;set v0:Q:=((p:Q)*G (p-1))*((p:Q)+1)*h7+F*h8;set ha:Q:=((D:Q)+2)^2;set Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(ha-15);set d2:Q:=u1*v1*ha-2*h8*h7*Tn;set d1:Q:=(u1*v0+u0*v1)*ha-((p:Q)+2)*h8*h7*Tn;set d0:Q:=u0*v0*ha-(p:Q)*h8*h7*Tn;have h5:(xdnZ:Q)=h8:=by dsimp only[xdnZ,h8];push_cast;rw[r]
 have h4:(xddZ:Q)=h7:=by dsimp only[xddZ,h7];push_cast;rw[r]
 have hd:(u1Z:Q)=u1:=by
  dsimp only[u1Z,u1,B];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,h2,t,h5,h4]
 have he:(u0Z:Q)=u0:=by
  dsimp only[u0Z,u0,B];simp only[Int.cast_mul,Int.cast_natCast,t,h4]
 have hf:(v1Z:Q)=v1:=by
  dsimp only[v1Z,v1,F];simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat,u,v,h5,h4]
 have hg:(v0Z:Q)=v0:=by
  dsimp only[v0Z,v0,F];simp only[Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_natCast,u,v,h5,h4]
 have h6:(d2Z:Q)=d2:=by
  dsimp only[d2Z,d2];simp only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hd,hf,f,h5,h4,j]
 have h9:(d1Z:Q)=d1:=by
  dsimp only[d1Z,d1];simp only[Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,hd,hg,he,hf,f,h5,h4,j]
 have hb:(d0Z:Q)=d0:=by
  dsimp only[d0Z,d0];simp only[Int.cast_sub,Int.cast_mul,Int.cast_natCast,he,hg,f,h5,h4,j]
 have hh:0< d2:=by
  have hQ:(0:Q)<(d2Z:Q):=Ku hd2_Z;rwa[h6]at hQ
 have hi:0<=d2*(b:Q)^2+d1*(b:Q)+d0:=by
  have hQ:(0:Q)<=((d2Z*b*b+d1Z*b+d0Z:ℤ):Q):=R hQa_Z;push_cast at hQ;rw[h6,h9,hb]at hQ;rwa[mul_assoc d2,<- sq]at hQ
 have hj:0<=d2*((c:Q)/(a:Q))^2+d1*((c:Q)/(a:Q))+d0:=by
  have hQ:(0:Q)<=((d2Z*c*c+d1Z*c*a+d0Z*a*a:ℤ):Q):=R hQb_Z;push_cast at hQ;rw[h6,h9,hb]at hQ;refine nonneg_of_mul_nonneg_right ?_ (show (0:Q)<(a:Q)^2 by exact_mod_cast (sq_pos_of_pos d));have hl:(a:Q)^2*(d2*((c:Q)/(a:Q))^2+d1*((c:Q)/(a:Q))+d0)=d2*(c:Q)^2+d1*(c:Q)*(a:Q)+d0*(a:Q)^2:=by
   have h0:(a:Q) ≠ 0:=(by exact_mod_cast d.ne');field_simp[h0]
  rw[hl];rwa[mul_assoc d2,<- sq,mul_assoc d0,<- sq]at hQ
 have hc:0<=2*d2*(b:Q)+d1\/2*d2*((c:Q)/(a:Q))+d1<=0\/d1^2<=4*d2*d0:=by
  rcases hmid_Z with (hda_Z | hdb_Z) | hdisc_Z
  . left;have hQ:(0:Q)<=((2*d2Z*b+d1Z:ℤ):Q):=R hda_Z;push_cast at hQ;rw[h6,h9]at hQ;exact hQ
  . right;left;have hQ:((2*d2Z*c+d1Z*a:ℤ):Q)<=(0:Q):=I0 hdb_Z;push_cast at hQ;rw[h6,h9]at hQ;have hm:0<=(a:Q)*-(2*d2*((c:Q)/(a:Q))+d1):=by
     have h0:(a:Q) ≠ 0:=(by exact_mod_cast d.ne');have hn:(a:Q)*-(2*d2*((c:Q)/(a:Q))+d1)=-(2*d2*(c:Q)+d1*(a:Q)):=(by field_simp[h0]);rw[hn];linarith only[hQ]
    have:=nonneg_of_mul_nonneg_right hm (by exact_mod_cast d)
    linarith only[this]
  . right;right;have hQ:((d1Z*d1Z:ℤ):Q)<=((4*d2Z*d0Z:ℤ):Q):=Si hdisc_Z;push_cast at hQ;rw[h6,h9,hb]at hQ;rwa[<- sq]at hQ
 have hk:=V7 hh (by exact_mod_cast g) i hi hj hc;exact Ok D p q s x y z h1 hk
lemma Sp (p s:ℕ)(A B E F:Q)(l m n q a b:ℤ) (r:1<=p) (j:0<=B*E) (f:(l:Q)=A) (g:(m:Q)=B) (h:(n:Q)=E) (i:(q:Q)=F) (k:(0:ℤ)<=a) (d:a<=(s:ℤ)) (e:(s:ℤ)<=b) (c :
 let H2 (sv:ℤ):ℤ:=l*q*(sv+1)*(4*sv+(p:ℤ))*(4*sv+(p:ℤ)) -
  4*m*n*sv*((p:ℤ)+2*sv)*((p:ℤ)+2*sv+1)
 let H2p (sv:ℤ):ℤ:=l*q*((4*sv+(p:ℤ))*(4*sv+(p:ℤ))+8*(sv+1)*(4*sv+(p:ℤ))) -
  4*m*n*(12*sv*sv+(8*(p:ℤ)+4)*sv+(p:ℤ)*((p:ℤ)+1))
 (if l*q<=m*n then decide (H2 a<=0) && decide (H2p a<=0)
  else decide (H2 a<=0) && decide (H2 b<=0) &&
   (decide (H2p a<=0) ||
    (decide (0<=3*(-H2 a)-(b-a)*H2p a) &&
     decide (0<=3*(-H2 b)+(b-a)*H2p b))))=true) :
 A*F*((s:Q)+1)*(4*(s:Q)+(p:Q))^2 -
  4*(B*E)*(s:Q)*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1)<=0:=by
 dsimp only at c
 by_cases hAF_le:l*q<=m*n
 . rw[if_pos hAF_le]at c;simp only[Bool.and_eq_true,decide_eq_true_eq]at c;have w:A*F<=B*E:=by
    have t:((l*q:ℤ):Q)<=((m*n:ℤ):Q):=(by exact_mod_cast hAF_le);push_cast at t;rw[f,g,h,i]at t;exact t
   have v:A*F*((a:Q)+1)*(4*(a:Q)+(p:Q))^2 -
    4*(B*E)*(a:Q)*((p:Q)+2*(a:Q))*((p:Q)+2*(a:Q)+1)<=0:=by
    have t:=I0 c.1;push_cast at t;rw[f,g,h,i]at t;exact Id t (by ring)
   have u:A*F*((4*(a:Q)+(p:Q))^2+8*((a:Q)+1)*(4*(a:Q)+(p:Q))) -
    4*(B*E)*(12*(a:Q)^2+(8*(p:Q)+4)*(a:Q)+(p:Q)*((p:Q)+1))<=0:=by
    have t:=I0 c.2;push_cast at t;rw[f,g,h,i]at t;exact Id t (by ring)
   exact Oi (by exact_mod_cast r) j w (by exact_mod_cast k)
    (by exact_mod_cast d) v u
 . rw[if_neg hAF_le]at c;simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]at c
   rcases c with ⟨⟨hHa_Z,hHb_Z⟩,hmid_Z⟩
   have v:A*F*((a:Q)+1)*(4*(a:Q)+(p:Q))^2 -
    4*(B*E)*(a:Q)*((p:Q)+2*(a:Q))*((p:Q)+2*(a:Q)+1)<=0:=by
    have t:=I0 hHa_Z;push_cast at t;rw[f,g,h,i]at t;exact Id t (by ring)
   have x:A*F*((b:Q)+1)*(4*(b:Q)+(p:Q))^2 -
    4*(B*E)*(b:Q)*((p:Q)+2*(b:Q))*((p:Q)+2*(b:Q)+1)<=0:=by
    have t:=I0 hHb_Z;push_cast at t;rw[f,g,h,i]at t;exact Id t (by ring)
   rcases hmid_Z with hHpa_Z | ⟨h3C1_Z,h3C2_Z⟩
   . have u:A*F*((4*(a:Q)+(p:Q))^2+8*((a:Q)+1)*(4*(a:Q)+(p:Q))) -
      4*(B*E)*(12*(a:Q)^2+(8*(p:Q)+4)*(a:Q)+(p:Q)*((p:Q)+1))<=0:=by
      have t:=I0 hHpa_Z;push_cast at t;rw[f,g,h,i]at t;exact Id t (by ring)
     exact Jc (by exact_mod_cast r) j (by exact_mod_cast k)
      (by exact_mod_cast d) (by exact_mod_cast e) v u x
   . have y:0<=3*-(A*F*((a:Q)+1)*(4*(a:Q)+(p:Q))^2 -
      4*(B*E)*(a:Q)*((p:Q)+2*(a:Q))*((p:Q)+2*(a:Q)+1))+
      ((b:Q)-(a:Q))*-(A*F*((4*(a:Q)+(p:Q))^2+8*((a:Q)+1)*(4*(a:Q)+(p:Q))) -
       4*(B*E)*(12*(a:Q)^2+(8*(p:Q)+4)*(a:Q)+(p:Q)*((p:Q)+1))):=by
      have t:=R h3C1_Z;push_cast at t;rw[f,g,h,i]at t;exact O t (by ring)
     have z:0<=3*-(A*F*((b:Q)+1)*(4*(b:Q)+(p:Q))^2 -
      4*(B*E)*(b:Q)*((p:Q)+2*(b:Q))*((p:Q)+2*(b:Q)+1)) -
      ((b:Q)-(a:Q))*-(A*F*((4*(b:Q)+(p:Q))^2+8*((b:Q)+1)*(4*(b:Q)+(p:Q))) -
       4*(B*E)*(12*(b:Q)^2+(8*(p:Q)+4)*(b:Q)+(p:Q)*((p:Q)+1))):=by
      have t:=R h3C2_Z;push_cast at t;rw[f,g,h,i]at t;exact O t (by ring)
     exact Jt (by exact_mod_cast d) (by exact_mod_cast e)
      (by linarith only[v]) (by linarith only[x]) y z
lemma V5 (m mp D p q:ℕ) (f:4<=D) (g:2*D<3*m) (h:2*D<=mp) (b:p+q=D) (a:2<=p) (c:1<=q) (d:1<=m-p) (i:2*q*m< p*mp) (e:I7 p q=true) :
 let s:ℕ:=m-p
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xq:Q:=G (2*mp-q)/G (mp-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xq)*(be_p+F*Xq):=by
 intro s al_p be_p B F Xq;have gt:m=p+s:=(by omega);have hX:=V4 m mp D p q h b a c d i;dsimp only at hX;set XD:Q:=G (4*D-q)/G (2*D-q);set Xm:Q:=(4*(s:Q)+(p:Q))/(2*(s:Q));dsimp only[I7]at e;set DZ:ℤ:=(p:ℤ)+(q:ℤ);set PZ:ℤ:=(p:ℤ)*(p:ℤ)+(p:ℤ)-1;set XZ:ℤ:=DZ+2+(p:ℤ);set YZ:ℤ:=(q:ℤ)+1;set AZ:ℤ:=((p:ℤ)+1)*((p:ℤ)+2);set BZ:ℤ:=(DZ+1+(p:ℤ))*((q:ℤ)+2);set EZ:ℤ:=(p:ℤ)*((p:ℤ)-1);set FZ:ℤ:=(q:ℤ)*(DZ+3+(p:ℤ));set u:ℤ:=(DZ+2)*(DZ+2);set ht:ℤ:=(DZ+1)*(DZ+1)*(DZ+1)*(DZ+3)*(u-15);set hh:ℤ:=(700*DZ+600)*PZ*XZ*YZ-56*(DZ+2)*XZ*YZ-55*(DZ+2)*PZ*(XZ*XZ+YZ*YZ);set hi:ℤ:=100*(DZ+2)*PZ*XZ*YZ;set h4:ℤ:=14*PZ*hi+25*((p:ℤ)-2)*hh;set z:ℤ:=50*hh;set l:ℤ:=(p:ℤ)*(2*(p:ℤ)+(q:ℤ));set n:ℤ:=2*(q:ℤ);set k:ℤ:=max 1 ((2*(q:ℤ)-(p:ℤ)+3)/3);have h5:0< hh:=by
  by_contra hc;push Not at hc;rw[if_pos hc]at e;exact Bool.false_ne_true e
 rw[if_neg (not_le.mpr h5)]at e;simp only[Bool.and_eq_true,decide_eq_true_eq]at e
 rcases e with ⟨⟨⟨hpm_ok,hnd_ok⟩,hs1_ok⟩,hc4_ok⟩
 have h6:(DZ:Q)=(D:Q):=by dsimp only[DZ];exact_mod_cast b
 have gu:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
 have hu:(AZ:Q)=G (p+1)*G (p+2):=by dsimp only[AZ];push_cast;ring
 have hv:(BZ:Q)=B:=by dsimp only[BZ,B];push_cast;rw[h6];ring
 have hw:(EZ:Q)=(p:Q)*G (p-1):=by dsimp only[EZ];rw[gu];push_cast;ring
 have hx:(FZ:Q)=F:=by dsimp only[FZ,F];push_cast;rw[h6];ring
 have k0:2*(q:ℤ)-(p:ℤ)+1<=3*(s:ℤ):=(by omega);have h0:k<=(s:ℤ):=by dsimp only[k];omega
 by_cases hs_eq1:s=1
 . have hk:k=1:=by
    have:1<=k:=by dsimp only[k];omega
    omega
   simp only[hk,beq_self_eq_true,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq]at hs1_ok
   rcases hs1_ok with hH1_1 | hdir
   ·
    have g3:1*n<=l:=by
     dsimp only[l,n]
     have:2*(q:ℤ)-(p:ℤ)+3<=5:=by dsimp only[k]at hk;omega
     nlinarith only[this,a,c]
    rw[hk,if_pos g3]at hnd_ok;simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]at hnd_ok;have gj:(G (p+1)*G (p+2))*F*(4*(D:Q)-(q:Q))^2*(s:Q)*((s:Q)+1)<=B*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))^2*((p:Q)+2*(s:Q))*((p:Q)+2*(s:Q)+1):=by
     have hQ:((AZ*FZ*(4*DZ-(q:ℤ))*(4*DZ-(q:ℤ))*2:ℤ):Q)<=((BZ*EZ*(2*DZ-(q:ℤ))*(2*DZ-(q:ℤ))*((p:ℤ)+2)*((p:ℤ)+3):ℤ):Q):=by
      exact_mod_cast hH1_1
     push_cast at hQ;rw[hu,hv,hw,hx,h6]at hQ;rw[hs_eq1,Nat.cast_one];linarith only[hQ,show (G (p+1))*G (p+2)*F*(4*(D:Q)-(q:Q))^2*1*(1+1)=G (p+1)*G (p+2)*F*(4*(D:Q)-(q:Q))*(4*(D:Q)-(q:Q))*2 by ring,show B*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))^2*((p:Q)+2*1)*((p:Q)+2*1+1)=B*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*((p:Q)+2)*((p:Q)+3) by ring]
    have h7:=Om D p q s b a c d gj;have w:0<=al_p:=by dsimp only[al_p];positivity
    have h8:0<=F:=by dsimp only[F];positivity
    have h9:=Gn w h8 hX.1 hX.2.1 h7;have g6:=hnd_ok.1.1.2;have hl:=R g6;have gk :
     let u1:Q:=G (p+1)*G (p+2)*(4*(D:Q)-(q:Q))+2*B*(2*(D:Q)-(q:Q));let u0:Q:=B*(2*(D:Q)-(q:Q))*(p:Q);let v1:Q:=2*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q));let v0:Q:=((p:Q)*G (p-1))*((p:Q)+1)*(2*(D:Q)-(q:Q))+F*(4*(D:Q)-(q:Q));let hr:Q:=((D:Q)+2)^2;let Tn:Q:=((D:Q)+1)^3*((D:Q)+3)*(hr-15)
     0<=(u1*v1*hr-2*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*Tn)*(s:Q)^2+((u1*v0+u0*v1)*hr-((p:Q)+2)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*Tn)*(s:Q)+(u0*v0*hr-(p:Q)*(4*(D:Q)-(q:Q))*(2*(D:Q)-(q:Q))*Tn):=by
     push_cast at hl;rw[hu,hv,hw,hx,h6]at hl;rw[hs_eq1];push_cast;exact O hl (by dsimp only[u,ht];push_cast;rw[h6];ring)
    exact le_trans (Ok D p q s b a c d gk) h9
   ·
    have gd:(2*((p:Q)+2)*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15)))<=((G (p+1)*G (p+2))*((p:Q)*G (p-1))*((p:Q)+3)+2*((p:Q)+2)*B*F)*((D:Q)+2)^2:=by
     have hQ:((2*((p:ℤ)+2)*ht:ℤ):Q)<=(((AZ*EZ*((p:ℤ)+3)+2*((p:ℤ)+2)*BZ*FZ)*u:ℤ):Q):=by
      exact_mod_cast hdir
     dsimp only[ht,u]at hQ;push_cast at hQ;rw[hu,hv,hw,hx,h6]at hQ;linarith only[hQ]
    have ge:G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=al_p*be_p+B*F:=by
     rw[<- sub_nonneg]
     have gl:(al_p*be_p+B*F)-G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)=(((G (p+1)*G (p+2))*((p:Q)*G (p-1))*((p:Q)+3)+2*((p:Q)+2)*B*F)*((D:Q)+2)^2 -
      2*((p:Q)+2)*(((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15))) /
      (2*((p:Q)+2)*((D:Q)+2)^2):=by
      dsimp only[al_p,be_p];rw[hs_eq1];push_cast;have h1:(p:Q)+2 ≠ 0:=(by positivity);have h2:(D:Q)+2 ≠ 0:=(by positivity);field_simp[h1,h2];ring
     rw[gl];exact div_nonneg (by linarith only[gd]) (by positivity)
    have g7:0<=al_p*(F*Xq)+(B/Xq)*be_p:=by
     dsimp only[al_p,be_p,B,F];positivity
    have g4:0< Xq:=hX.1;have gm:(al_p+B/Xq)*(be_p+F*Xq)=al_p*be_p+B*F+(al_p*(F*Xq)+(B/Xq)*be_p):=by
     field_simp[g4.ne'];ring
    linarith only[ge,g7,gm]
 ·
  have gv:2<=s:=(by omega);set ha:ℤ:=h4/z;set x:ℤ:=l/n;set y:ℤ:=max 2 k;have r:y<=(s:ℤ):=by dsimp only[y];omega
  have hb:(0:ℤ)< hi:=by
   dsimp only[hi,DZ,PZ,XZ,YZ];have k1:5<=(p:ℤ)*(p:ℤ)+(p:ℤ)-1:=(by nlinarith only[a]);have h1:0<(p:ℤ)+(q:ℤ)+2:=(by omega);have h2:0<(p:ℤ)+(q:ℤ)+2+(p:ℤ):=(by omega);have h3:0<(q:ℤ)+1:=(by omega);positivity
  have v:(0:ℤ)< z:=by dsimp only[z];omega
  by_cases hs_gt_sm:ha<(s:ℤ)
  ·
   set R8:Q:=(hh:Q)/(hi:Q);have hy:0< R8:=div_pos (by exact_mod_cast h5) (by exact_mod_cast hb);have g8:R8=7-8/G (D+2)-14/25*(1/((p:Q)^2+(p:Q)-1)) -
    11/20*(G (D+p+2)/G (q+1)+G (q+1)/G (D+p+2)):=by
    have gn:(2:Q)<=(p:Q):=(by exact_mod_cast a);have g9:(0:Q)<(p:Q)^2+(p:Q)-1:=(by nlinarith only[gn]);have gw:(PZ:Q)=(p:Q)^2+(p:Q)-1:=by dsimp only[PZ];push_cast;ring
    dsimp only[R8,hh,hi,XZ,YZ];push_cast;rw[h6,gw];set P:Q:=(p:Q)^2+(p:Q)-1;have gx:P ≠ 0:=g9.ne';have go:(D:Q)+2 ≠ 0:=(by positivity);have gy:(D:Q)+(p:Q)+2 ≠ 0:=(by positivity);have gz:(q:Q)+1 ≠ 0:=(by positivity);have hX0':(D:Q)+2+(p:Q) ≠ 0:=(by positivity);field_simp[gx,go,gy,hX0',gz];ring
   have hz:7/25*((p:Q)^2+(p:Q)-1)/R8+(p:Q)/2-1<=(s:Q):=by
    have ga:7/25*((p:Q)^2+(p:Q)-1)/R8+(p:Q)/2-1=(h4:Q)/(z:Q):=by
     dsimp only[R8,h4,z,PZ];push_cast;have gp:(hh:Q) ≠ 0:=(by exact_mod_cast h5.ne');have gq:(hi:Q) ≠ 0:=(by exact_mod_cast hb.ne');field_simp[gp,gq];ring
    rw[ga,div_le_iff₀ (by exact_mod_cast v)];have hd:h4<(ha+1)*z:=by
     dsimp only[ha];have he:=Int.mul_ediv_add_emod h4 z;have gf:=Int.emod_lt_of_pos h4 v;nlinarith only[he,gf]
    have gr:h4<=(s:ℤ)*z:=(by nlinarith only[hd,hs_gt_sm,v]);exact_mod_cast gr
   exact Iy p q D s Xq R8 f b a c gv hX.1 hy (le_of_eq g8) hz
  ·
   push Not at hs_gt_sm;have hf:y<=ha:=le_trans r hs_gt_sm;rw[if_pos hf]at hc4_ok;simp only[Bool.and_eq_true]at hc4_ok
   rcases hc4_ok with ⟨hh1_ok,hh2_ok⟩
   have j:(0:ℤ)< n:=by dsimp only[n];omega
   by_cases hs_le_s0:(s:ℤ)<=x
   ·
    set t:ℤ:=min ha x;have hj:(s:ℤ)<=t:=le_min hs_gt_sm hs_le_s0;have hg:y<=t:=le_trans r hj;rw[if_pos hg,decide_eq_true_eq]at hh1_ok;have gb:(G (p+1)*G (p+2))*F*(4*(D:Q)-(q:Q))^2*(t:Q)*((t:Q)+1)<=B*((p:Q)*G (p-1))*(2*(D:Q)-(q:Q))^2*((p:Q)+2*(t:Q))*((p:Q)+2*(t:Q)+1):=by
     have hQ:((AZ*FZ*(4*DZ-(q:ℤ))*(4*DZ-(q:ℤ))*t*(t+1):ℤ):Q)<=((BZ*EZ*(2*DZ-(q:ℤ))*(2*DZ-(q:ℤ))*((p:ℤ)+2*t)*((p:ℤ)+2*t+1):ℤ):Q):=by
      exact_mod_cast hh1_ok
     push_cast at hQ;rw[hu,hv,hw,hx,h6]at hQ;linarith only[hQ]
    have gg:=Hr (hp:=by exact_mod_cast (show 1<=p by omega)) (s1:=(s:Q))
     (by positivity) (by exact_mod_cast (show 0< s by omega))
     (by exact_mod_cast hj) gb
    have h7:=Om D p q s b a c d gg;have w:0<=al_p:=by dsimp only[al_p];positivity
    have h8:0<=F:=by dsimp only[F];positivity
    have h9:=Gn w h8 hX.1 hX.2.1 h7;have hm:k*n<=l:=by
     have hd:x*n<=l:=by
      dsimp only[x];have he:=Int.mul_ediv_add_emod l n;have gh:=Int.emod_nonneg l j.ne';nlinarith only[he,gh]
     nlinarith only[h0,hs_le_s0,hd,j]
    rw[if_pos hm]at hnd_ok;simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]at hnd_ok;have hs:(u:Q)=((D:Q)+2)^2:=by dsimp only[u];push_cast;rw[h6];ring
    have gs:(ht:Q)=((D:Q)+1)^3*((D:Q)+3)*(((D:Q)+2)^2-15):=by
     dsimp only[ht];push_cast;rw[h6,hs];ring
    have hq:(s:Q)<=(l:Q)/(n:Q):=by
     rw[le_div_iff₀ (by exact_mod_cast j)];have hd:x*n<=l:=by
      dsimp only[x];have he:=Int.mul_ediv_add_emod l n;have gh:=Int.emod_nonneg l j.ne';nlinarith only[he,gh]
     exact_mod_cast (show (s:ℤ)*n<=l by nlinarith only[hs_le_s0,hd,j])
    exact le_trans (So D p q s DZ AZ BZ EZ FZ u ht k l n
     b a c d h6 hu hv hw hx hs gs j h0 hq hnd_ok) h9
   ·
    push Not at hs_le_s0;set gc:ℤ:=max y (x+1);have hn:gc<=(s:ℤ):=max_le r (by omega);have g0:gc<=ha:=le_trans hn hs_gt_sm;rw[if_pos g0]at hh2_ok;have gi:=Sp p s (G (p+1)*G (p+2)) B
     ((p:Q)*G (p-1)) F AZ BZ EZ FZ gc ha
     (by omega) (by dsimp only[B];positivity) hu hv hw hx
     (by dsimp only[gc,y];omega) hn hs_gt_sm hh2_ok
    have h7:=On D p q s b a c d gi;have w:0<=al_p:=by dsimp only[al_p];positivity
    have h8:0<=F:=by dsimp only[F];positivity
    have h9:=Gn w h8 hX.1 hX.2.2 h7
    rcases hpm_ok with ⟨⟨_hc3_Z,hb0_Z⟩,hdisc_Z⟩
    set g5:ℤ:=if k*n<=l then l else k;set ho:ℤ:=if k*n<=l then n else 1;have g1:(0:Q)<(ho:Q):=by
     dsimp only[ho];split_ifs;exact_mod_cast j;norm_num
    have g2:(g5:Q)<=(s:Q)*(ho:Q):=by
     dsimp only[g5,ho];split_ifs
     . have hd:l<(x+1)*n:=by
        dsimp only[x];have he:=Int.mul_ediv_add_emod l n;have gf:=Int.emod_lt_of_pos l j;nlinarith only[he,gf]
       exact_mod_cast (show l<=(s:ℤ)*n by nlinarith only[hd,hs_le_s0,j])
     . exact_mod_cast (show k<=(s:ℤ)*1 by omega)
    exact le_trans (Sn D p q s g5 ho b a c d g1 g2 hb0_Z hdisc_Z) h9
lemma Kv {q n p:ℕ}(h:St q n=true)(hp:p< n)(a:2<=p)(b:4<=p+q) : I7 p q=true:=by
 induction n with
 | zero=> omega
 | succ k ih=>
  unfold St at h;simp only[Bool.and_eq_true]at h
  by_cases hpk:p=k
  . subst hpk;rw[if_pos ⟨a,b⟩]at h;exact h.1
  . exact ih h.2 (by omega)
lemma Gs {lo n p q:ℕ}(h:Ic lo n=true) (b:lo<=q) (c:q< lo+n) (d:2<=p) (a:p<4*q) (e:4<=p+q) : I7 p q=true:=by
 induction n with
 | zero=> omega
 | succ k ih=>
  unfold Ic at h;simp only[Bool.and_eq_true]at h
  by_cases hqk:q=lo+k
  . subst hqk;exact Kv h.1 a d e
  . exact ih h.2 (by omega)
lemma Sq {p q:ℕ}(c:1<=q)(e:q<=39) (a:2<=p) (d:p<=4*q-1) (b:4<=p+q) : I7 p q=true:=by
 have f:p<4*q:=by omega
 by_cases h1:q<=12
 . exact Gs Xa c (by omega) a f b
 . by_cases h2:q<=18
   . exact Gs Xb (by omega) (by omega) a f b
   . by_cases h3:q<=23
     . exact Gs Xc (by omega) (by omega) a f b
     . by_cases h4:q<=27
       . exact Gs Xd (by omega) (by omega) a f b
       . by_cases h5:q<=30
         . exact Gs Xe (by omega) (by omega) a f b
         . by_cases h6:q<=33
           . exact Gs Xf (by omega) (by omega) a f b
           . by_cases h7:q<=36
             . exact Gs Xg (by omega) (by omega) a f b
             . exact Gs Xh (by omega) (by omega) a f b
lemma Ub {q n p:ℕ}(h:O4 q n=true)(hp:p< n) (b:16<=p) (c:2*p<=q) (a:500*q<42*p*p+667*p-1042) : I7 p q=true:=by
 induction n with
 | zero=> omega
 | succ k ih=>
  unfold O4 at h;simp only[Bool.and_eq_true]at h
  by_cases hpk:p=k
  . subst hpk;rw[if_pos ⟨b,c,a⟩]at h;exact h.1
  . exact ih h.2 (by omega)
lemma K9 {n p q:ℕ}(h:Rd n=true)(f:q< n)(b:40<=q) (c:16<=p) (e:p<=20) (d:2*p<=q) (a:500*q<42*p*p+667*p-1042) : I7 p q=true:=by
 induction n with
 | zero=> omega
 | succ k ih=>
  unfold Rd at h;simp only[Bool.and_eq_true]at h
  by_cases hqk:q=k
  . subst hqk;rw[if_pos b]at h;exact Ub h.1 (by omega) c d a
  . exact ih h.2 (by omega)
lemma Sr (m mp D p q:ℕ) (f:4<=D) (e:2*D<3*m) (g:2*D<=mp) (a:p+q=D) (b:2<=p) (h:40<=q) (c:2*p<=q) (d:1<=m-p) (i:2*q*m< p*mp) :
 let s:ℕ:=m-p
 let al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s)
 let be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1)
 let B:Q:=G (D+p+1)*G (q+2)
 let F:Q:=(q:Q)*G (D+p+3)
 let Xq:Q:=G (2*mp-q)/G (mp-q)
 G (D+1)^3*G (D+3)*(1-15/G (D+2)^2)<=(al_p+B/Xq)*(be_p+F*Xq):=by
 intro s al_p be_p B F Xq;have hg:m=p+s:=(by omega);have hh:2<=s:=(by omega);have hX:=V4 m mp D p q g a b (by omega) d i;dsimp only at hX;have n:(5:Q)<=7-8/G (D+2)-14/25*(1/((p:Q)^2+(p:Q)-1)) -
  11/20*(G (D+p+2)/G (q+1)+G (q+1)/G (D+p+2)):=by
  have h6:(44:Q)<=G (D+2):=(by exact_mod_cast (show 44<=D+2 by omega));have hi:8/G (D+2)<=8/44:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[h6]
  have h7:(2:Q)<=(p:Q):=(by exact_mod_cast b);have h8:(5:Q)<=(p:Q)^2+(p:Q)-1:=(by nlinarith only[h7]);have h9:14/25*(1/((p:Q)^2+(p:Q)-1))<=14/125:=by
   have:1/((p:Q)^2+(p:Q)-1)<=1/5:=by rw[div_le_div_iff₀ (by linarith only[h8]) (by norm_num)];linarith only[h8]
   linarith only[this]
  have hj:G (D+p+2)/G (q+1)+G (q+1)/G (D+p+2)<=5/2:=by
   set X:Q:=G (D+p+2);set Y:Q:=G (q+1);have u:0< X:=by dsimp only[X];positivity
   have l:0< Y:=by dsimp only[Y];positivity
   have h1:Y<=X:=by dsimp only[X,Y];exact_mod_cast (show q+1<=D+p+2 by omega)
   have h2:X<=2*Y:=by dsimp only[X,Y];exact_mod_cast (show D+p+2<=2*(q+1) by omega)
   have hk:5/2-(X/Y+Y/X)=(2*Y-X)*(2*X-Y)/(2*X*Y):=by
    field_simp[u.ne',l.ne'];ring
   have hl:0<=(2*Y-X)*(2*X-Y)/(2*X*Y):=div_nonneg (mul_nonneg (by linarith only[h2]) (by linarith only[h1,l])) (by positivity);linarith only[hk,hl]
  linarith only[hi,h9,hj]
 set sm:Q:=(84*(p:Q)^2+834*(p:Q)-1584)/1500;have v:7/25*((p:Q)^2+(p:Q)-1)/5+(p:Q)/2-1=sm:=by
  dsimp only[sm];ring
 by_cases hs_sm:sm<=(s:Q)
 . rw[<- v]at hs_sm;exact Iy p q D s Xq 5 f a b (by omega) hh hX.1 (by norm_num) n hs_sm
 . push Not at hs_sm;have y:2*(q:ℤ)-(p:ℤ)+1<=3*(s:ℤ):=(by omega);have r:2*(q:Q)-(p:Q)+1<=(s:Q)*3:=by
    have hQ:((2*(q:ℤ)-(p:ℤ)+1:ℤ):Q)<=((3*(s:ℤ):ℤ):Q):=(by exact_mod_cast y);push_cast at hQ;linarith only[hQ]
   have ha:(2*(q:Q)-(p:Q)+1)/3<=(s:Q):=by
    rw[div_le_iff₀ (by norm_num)];exact r
   have k:500*q<42*p*p+667*p-1042:=by
    have hb:(2*(q:Q)-(p:Q)+1)/3<(84*(p:Q)^2+834*(p:Q)-1584)/1500:=lt_of_le_of_lt ha hs_sm;have hd:500*(q:ℤ)+1042<42*(p:ℤ)*(p:ℤ)+667*(p:ℤ):=by
     have:500*(q:Q)+1042<42*(p:Q)*(p:Q)+667*(p:Q):=by linarith only[hb]
     exact_mod_cast this
    have hn:500*q+1042<42*p*p+667*p:=(by exact_mod_cast hd);omega
   have he:16<=p:=by
    by_contra hc;push Not at hc;have h1:42*p*p+667*p<=42*15*15+667*15:=(by nlinarith only[hc]);omega
   by_cases hp20:p<=20
   ·
    have ho:q<=58:=by
     have h1:42*p*p+667*p<=42*20*20+667*20:=(by nlinarith only[hp20]);omega
    have hm:=K9 Ks (by omega) h he hp20 c k;exact V5 m mp D p q f e g a b (by omega) d i hm
   ·
    have x:21<=p:=(by omega);have j:=Sl D p q a x c k;dsimp only at j;have z:=Jt ha hs_sm.le j.1 j.2.1 j.2.2.1 j.2.2.2;have h0:=On D p q s a b (by omega) d z;have w:0<=al_p:=by dsimp only[al_p];positivity
    have h3:0<=F:=by dsimp only[F];positivity
    have h4:=Gn w h3 hX.1 hX.2.2 h0;have hf:=Sj D p q a b (by omega);dsimp only at hf;have t:=Sm D p q a x c k;dsimp only at t;have h5:=Iz (by norm_num:(0:Q)<3) hf r t.1 t.2;exact le_trans (Ol D p q s a b (by omega) d h5) h4
lemma Xo (m mp D p q:ℕ) (e:4<=D) (a:2*D<3*m) (d:m<=mp) (c:2*D<=mp) (f:p+q=D) (g:2<=p) (j:1<=q) (b:p<=4*q-1) (h:1<=m-p) (i:2*q*m< p*mp) : G (D+1)^3*G (D+3)* (1-15/G (D+2)^2-5/G (m+mp+7))<= (G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+ G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))* ((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+ (q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q)):=by
 set s:ℕ:=m-p;set al_p:Q:=G (p+1)*G (p+2)*(s:Q)/G (p+2*s);set be_p:Q:=(p:Q)*G (p-1)*G (p+2*s+1)/G (s+1);set B:Q:=G (D+p+1)*G (q+2);set F:Q:=(q:Q)*G (D+p+3);have l :
  (G (p+1)*G (p+2)*G (m-p)/G (2*m-p)+G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*
  ((p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p)+(q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q))=
  (al_p+B/(G (2*mp-q)/G (mp-q)))*
  (be_p+F*(G (2*mp+1-q)/G (mp+1-q))):=by
  dsimp only[al_p,be_p,B,F];rw[show m-p=s from rfl,show 2*m-p=p+2*s by omega,show 2*m+1-p=p+2*s+1 by omega,show m+1-p=s+1 by omega];have n:G (mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp-q ≠ 0 by omega)
  have r:G (2*mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-q ≠ 0 by omega)
  have t:G (mp+1-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-q ≠ 0 by omega)
  field_simp[n,r,t]
 rw[l];refine Ir m mp D q al_p be_p B F e d c (by omega)
  (by dsimp only[al_p];positivity) (by dsimp only[be_p];positivity)
  (by dsimp only[B];positivity) (by dsimp only[F];positivity) ?_
 by_cases hq39:q<=39
 . exact V5 m mp D p q e a c f g j h i
    (Sq j hq39 g b (by omega))
 . have k:40<=q:=by omega
   by_cases h2pq:2*p<=q
   . exact Sr m mp D p q e a c f g k h2pq h i
   . exact Sk m mp D p q d c f k (by omega) b h i
lemma H8 (u w:ℕ->ℤ)(m mp D:ℕ) (f:∀ i,0<=u i) (g:∀ j,0<=w j) (a:∀ i,m< i->u i=0) (_hw_zero:∀ j,mp< j->w j=0) (d:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (e:∀ j< mp,((j+1:ℕ):ℤ)*((2*mp-j:ℕ):ℤ)*w (j+1)= ((j+2:ℕ):ℤ)*((mp-j:ℕ):ℤ)*w j) (k:4<=D) (b:2*D<3*m) (c:m<=mp) (h:2*D<=mp) : (1-15/G (D+2)^2-5/G (m+mp+7))* (∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2<= (∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))* (∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)):=by
 have hb:=H1 u w D;have hd:=H4 u w D;set l:ℕ->Q:=fun p=> (if p< m then (G (p+1))*G (p+2)*G (m-p)/G (2*m-p) else 0)+G (D+p+1)*G (D-p+2)*G (mp-(D-p))/G (2*mp-(D-p));set n:ℕ->Q:=fun p=> (if 1<=p then (p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p) else 0)+(if p< D then (G (D-p))*G (D+p+3)*G (2*mp+1-(D-p))/G (mp+1-(D-p)) else 0);have h4:(G (D+1)^2)*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))=∑ p∈range (D+1),l p*((u p:Q)*(w (D-p):Q)):=by
  rw[hb];refine sum_congr rfl fun p hp=> ?_;rw[mem_range]at hp;set q:ℕ:=D-p;have he:q< mp:=(by omega);have hq:=Gt e he;have h5:D+1-p=q+1:=(by omega);have r:(G (p+1)^2)*(u (p+1):Q)*(w q:Q)=(if p< m then (G (p+1))*G (p+2)*G (m-p)/G (2*m-p) else 0)*((u p:Q)*(w q:Q)):=by
   by_cases t:p< m
   . rw[if_pos t,Gt d t];have h6:G (p+1) ≠ 0:=(by positivity);have hf:G (2*m-p) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*m-p ≠ 0 by omega)
     field_simp[h6,hf]
   . rw[if_neg t,a (p+1) (by omega)];simp
  have s:G (D+1+p)*G (q+1)*(u p:Q)*(w (D+1-p):Q)=(G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((u p:Q)*(w q:Q)):=by
   rw[h5,hq];have h7:G (q+1) ≠ 0:=(by positivity);have h9:G (2*mp-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show 2*mp-q ≠ 0 by omega)
   rw[show D+1+p=D+p+1 by omega];field_simp[h7,h9]
  dsimp only[l];linarith only[r,s,show
   ((if p< m then (G (p+1))*G (p+2)*G (m-p)/G (2*m-p) else 0)+G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((u p:Q)*(w q:Q))=
   (if p< m then (G (p+1))*G (p+2)*G (m-p)/G (2*m-p) else 0)*((u p:Q)*(w q:Q))+
   (G (D+p+1)*G (q+2)*G (mp-q)/G (2*mp-q))*((u p:Q)*(w q:Q)) by ring]
 have h8:∑ p∈range (D+1),n p*((u p:Q)*(w (D-p):Q))<=G (D+1)*G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)):=by
  rw[hd];refine sum_le_sum fun p hp=> ?_;rw[mem_range]at hp;set q:ℕ:=D-p
  by_cases t:m< p
  . rw[a p t];simp only[Int.cast_zero,zero_mul,mul_zero];have h1:0<=(if 1<=p then ((p:Q)^2-1)*(u (p-1):Q)*(w q:Q) else 0):=by
     split_ifs with hp1
     . have hl:(1:Q)<=(p:Q):=(by exact_mod_cast hp1);have hr:0<=(p:Q)^2-1:=(by nlinarith only[hl]);have hu':(0:Q)<=(u (p-1):Q):=(by exact_mod_cast f (p-1));have hw':(0:Q)<=(w q:Q):=(by exact_mod_cast g q);exact mul_nonneg (mul_nonneg hr hu') hw'
     . exact le_rfl
    have h2:(0:Q)<=(if p< D then 0 else 0):=by split_ifs<;> exact le_rfl
    exact add_nonneg h1 h2
  . push Not at t;have r:(if 1<=p then (p:Q)*G (p-1)*G (2*m+1-p)/G (m+1-p) else 0)*((u p:Q)*(w q:Q))=(if 1<=p then ((p:Q)^2-1)*(u (p-1):Q)*(w q:Q) else 0):=by
     by_cases hp1:1<=p
     . rw[if_pos hp1,if_pos hp1,Ib d hp1 t];have hs:G (p-1)=(p:Q)-1:=by (try dsimp[G]);exact_mod_cast (show ((p-1:ℕ):ℤ)=(p:ℤ)-1 by omega)
       have h6:G (p+1) ≠ 0:=(by positivity);have hm:G (m+1-p) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show m+1-p ≠ 0 by omega)
       rw[hs];push_cast;field_simp[h6,hm];ring
     . rw[if_neg hp1,if_neg hp1,zero_mul]
    have s:(if p< D then (q:Q)*G (D+p+3)*G (2*mp+1-q)/G (mp+1-q) else 0)*((u p:Q)*(w q:Q))=(if p< D then (G (q+1))*G (D+3+p)*(u p:Q)*(w (q-1):Q) else 0):=by
     by_cases v:p< D
     . rw[if_pos v,if_pos v,Ib e (by omega) (by omega)];have h7:G (q+1) ≠ 0:=(by positivity);have hg:G (mp+1-q) ≠ 0:=by (try dsimp[G]);exact_mod_cast (show mp+1-q ≠ 0 by omega)
       rw[show D+3+p=D+p+3 by omega];field_simp[h7,hg]
     . rw[if_neg v,if_neg v,zero_mul]
    apply le_of_eq;dsimp only[n];rw[add_mul,r,s]
 have ht:∀ p∈range (D+1),0<(u p:Q)*(w (D-p):Q)->G (D+1)^3*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))<=l p*n p:=by
  intro p hp hpos;rw[mem_range]at hp;have t:p<=m:=by
   by_contra hc;push Not at hc;have h0:(u p:Q)*(w (D-p):Q)=0:=by rw[a p hc];simp
   linarith only[hpos,h0]
  set q:ℕ:=D-p;have hh:p+q=D:=by omega
  by_cases hp0:p=0
  . subst hp0;have hv:D-0=D:=(by omega);dsimp only[l,n];simp only[hv,show 0< m by omega,↓reduceIte,Nat.sub_zero,zero_add,show ¬ (1:ℕ)<=0 by omega,show (0:ℕ)< D by omega,add_zero];rw[show (G (0+1))*G (0+2)=2 by norm_num];exact Yn m mp D k b c h
  . by_cases hp1':p=1
    . subst hp1';have hx:1< m:=(by omega);dsimp only[l,n];simp only[hx,↓reduceIte,show (1:ℕ)<=1 from le_rfl,show 1< D by omega,Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,zero_div,zero_add];have h1:D-1+2=D+1:=(by omega);have h2:D+1+1=D+2:=(by omega);have h3:D+1+3=D+4:=(by omega);rw[h1,h2,h3,show (G (1+1))*G (1+2)=6 by norm_num];exact Yo m mp D k b c h
    . have hn:2<=p:=by omega
      by_cases hq0:q=0
      . have v:p=D:=(by omega);rw[v];dsimp only[l,n];simp only[Nat.sub_self,zero_add,Nat.sub_zero,show 1<=D by omega,show ¬ D< D by omega,↓reduceIte,add_zero];rw[show D+D+1=2*D+1 by omega,show (G (2))=2 by norm_num];exact Yl m mp D k (by omega) h
      . have h5:1<=q:=(by omega);have v:p< D:=by omega
        by_cases hpm_eq:p=m
        . rw[hpm_eq];dsimp only[l,n];simp only[show ¬ m< m by omega,↓reduceIte,zero_add,show 1<=m by omega,show m< D by omega];exact Ym m mp D (D-m) k b c h (by omega) (by omega)
        . have ha:p< m:=(by omega);have hi:1<=m-p:=(by omega);dsimp only[l,n];simp only[ha,↓reduceIte,show 1<=p by omega,v]
          by_cases hc1:p*mp<=2*q*m
          . exact Y5 m mp D p q k b c h hh hn h5 hi hc1
          . push Not at hc1
            by_cases h4q:4*q<=p
            . exact Xn m mp D p q c h hh h5 h4q hi
            . exact Xo m mp D p q k b c h hh hn h5 (by omega) hi hc1
 have hj:0<=G (D+1)^3*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7)):=by
  have hy:(6:Q)<=G (D+2):=(by exact_mod_cast (show 6<=D+2 by omega));have ho:(15:Q)<=G (m+mp+7):=(by exact_mod_cast (show 15<=m+mp+7 by omega));have h1:15/G (D+2)^2<=15/36:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only[hy]
  have h2:5/G (m+mp+7)<=5/15:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[ho]
  exact mul_nonneg (by positivity) (by linarith only[h1,h2])
 have hz:=Gm (range (D+1)) (fun p=>(u p:Q)*(w (D-p):Q)) l n
  (G (D+1)^3*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7)))
  hj
  (fun p _=> mul_nonneg (by exact_mod_cast f p) (by exact_mod_cast g (D-p)))
  (fun p _=> by dsimp only[l];split_ifs<;> positivity)
  (fun p _=> by dsimp only[n];split_ifs<;> positivity)
  ht
 have x:0<=∑ p∈range (D+1),l p*((u p:Q)*(w (D-p):Q)):=by
  refine sum_nonneg fun p _=> mul_nonneg (by dsimp only[l];split_ifs<;> positivity)
   (mul_nonneg (by exact_mod_cast f p) (by exact_mod_cast g (D-p)))
 have y:(∑ p∈range (D+1),l p*((u p:Q)*(w (D-p):Q)))*(∑ p∈range (D+1),n p*((u p:Q)*(w (D-p):Q)))<=(G (D+1)^3*G (D+3))*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=by
  calc (∑ p∈range (D+1),l p*((u p:Q)*(w (D-p):Q)))*(∑ p∈range (D+1),n p*((u p:Q)*(w (D-p):Q)))
        <=(∑ p∈range (D+1),l p*((u p:Q)*(w (D-p):Q)))*(G (D+1)*G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=mul_le_mul_of_nonneg_left h8 x
   _=(G (D+1)^2*(∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q)))*(G (D+1)*G (D+3)*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=by
    rw[<- h4]
   _=(G (D+1)^3*G (D+3))*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=by ring
 have hk:=le_trans hz y;have z:(0:Q)<G (D+1)^3*G (D+3):=(by positivity);have hcomb':(G (D+1)^3*G (D+3))*((1-15/G (D+2)^2-5/G (m+mp+7))*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2)<=(G (D+1)^3*G (D+3))*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q))):=by
  linarith only[hk,show (G (D+1))^3*G (D+3)*(1-15/G (D+2)^2-5/G (m+mp+7))*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2=(G (D+1)^3*G (D+3))*((1-15/G (D+2)^2-5/G (m+mp+7))*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2) by ring]
 exact le_of_mul_le_mul_left hcomb' z
lemma Ao (n:ℕ):M n 0=1:=by
 unfold M shift;simp[I3]
lemma Ye {n:ℕ}(a:5<=n):M n 1=(n:ℤ)-2:=by
 unfold M shift;simp only[le_refl,show ¬ (2:ℕ)<=1 by omega,↓reduceIte,Nat.sub_self,I3,mul_zero,sub_zero];rw[Je (v:=n-1) (by omega)]
 have:((n-1:ℕ):ℤ)=(n:ℤ)-1:=by omega
 linarith
lemma Ul {n:ℕ}(a:6<=n) : 2*M n 2=2*((n:ℤ)-3)+((n:ℤ)-5)*((n:ℤ)-2)+2*((n:ℤ)-4)-4:=by
 unfold M shift;simp only[show (1:ℕ)<=2 by omega,le_refl,↓reduceIte,show (2:ℕ)-1=1 by omega,Nat.sub_self,I3];have d:=Je (v:=n) (by omega);have b:=Ik (v:=n-1) (by omega);have c:=Je (v:=n-1) (by omega);have e:((n-1:ℕ):ℤ)=(n:ℤ)-1:=(by omega);rw[e]at b c;linarith
lemma Kw {n:ℕ}(a:7<=n) : 6*M n 3=3*((n:ℤ)-4)*((n:ℤ)-1)+((n:ℤ)-6)*((n:ℤ)-2)*((n:ℤ)-1)+ 3*((n:ℤ)-5)*((n:ℤ)-2)-12*((n:ℤ)-4):=by
 unfold M shift;simp only[show (1:ℕ)<=3 by omega,show (2:ℕ)<=3 by omega,↓reduceIte,show (3:ℕ)-1=2 by omega,show (3:ℕ)-2=1 by omega];have f:=Ik (v:=n) (by omega);have b:=Jf (v:=n-1) (by omega);have c:=Ik (v:=n-1) (by omega);have d:=Je (v:=n-1) (by omega);have e:((n-1:ℕ):ℤ)=(n:ℤ)-1:=(by omega);rw[e]at b c d;linarith
lemma Ap {n j:ℕ}(a:18<=n) : 8*M n 1*shift (P (n-1) j) 1 1<= 3*(M n 1^2-M n 0*M n 2)+ 4*(M n 0*shift (P (n-1) j) 1 2+M n 2*shift (P (n-1) j) 1 0):=by
 have b:shift (P (n-1) j) 1 1=1:=by
  unfold shift P;simp[I3]
 have c:0<=shift (P (n-1) j) 1 0:=by unfold shift;simp
 have d:0<=shift (P (n-1) j) 1 2:=by unfold shift;simp[J1]
 have e:0<=M n 0:=Go (by omega) (by omega);have f:0<=M n 2:=Go (by omega) (by omega);have g:0<=4*(M n 0*shift (P (n-1) j) 1 2+M n 2*shift (P (n-1) j) 1 0):=by
  nlinarith [mul_nonneg e d,mul_nonneg f c]
 rw[b,mul_one]
 suffices h:8*M n 1<=3*(M n 1^2-M n 0*M n 2) by linarith
 have i:=Ao n;have k:=Ye (n:=n) (by omega);have m:=Ul (n:=n) (by omega);have l:=Yz ((n:ℤ)-18) (by omega);have hm2':2*M n 2=(n:ℤ)^2-3*(n:ℤ)-8:=(by linarith);have q:16*M n 1<=3*(2*M n 1^2-2*(M n 0*M n 2)):=by
  rw[i,one_mul,k,hm2'];have p:3*(2*((n:ℤ)-2)^2-((n:ℤ)^2-3*(n:ℤ)-8))-16*((n:ℤ)-2)=3*(2*(((n:ℤ)-18+18)-2)^2-(((n:ℤ)-18+18)^2-3*((n:ℤ)-18+18)-8)) -
   16*(((n:ℤ)-18+18)-2):=by ring
  linarith
 linarith
lemma Aq {n j:ℕ}(c:18<=n)(a:3<=j)(b:2*j<=n) : 8*M n 2*shift (P (n-1) j) 1 2<= 3*(M n 2^2-M n 1*M n 3)+ 4*(M n 1*shift (P (n-1) j) 1 3+M n 3*shift (P (n-1) j) 1 1):=by
 have m:0<=shift (P (n-1) j) 1 1:=by unfold shift;simp[J1]
 have p:0<=shift (P (n-1) j) 1 3:=by unfold shift;simp[J1]
 have q:0<=M n 1:=Go (by omega) (by omega);have z:0<=M n 2:=Go (by omega) (by omega);have s:0<=M n 3:=Go (by omega) (by omega);have t:0<=4*(M n 1*shift (P (n-1) j) 1 3+M n 3*shift (P (n-1) j) 1 1):=by
  nlinarith [mul_nonneg q p,mul_nonneg s m]
 have d:shift (P (n-1) j) 1 2<=(n:ℤ)-7:=by
  unfold shift;simp only[show (1:ℕ)<=2 by omega,↓reduceIte,show (2:ℕ)-1=1 by omega];have h1:=Ar (n:=n-1) (j:=j) (r:=1) a (by omega);rw[show n-1 - 3=n-4 by omega,Je (v:=n-4) (by omega)]at h1;have e:((n-4:ℕ):ℤ)=(n:ℤ)-4:=(by omega);linarith
 have k:8*M n 2*shift (P (n-1) j) 1 2<=8*M n 2*((n:ℤ)-7):=mul_le_mul_of_nonneg_left d (by linarith)
 suffices h:8*M n 2*((n:ℤ)-7)<=3*(M n 2^2-M n 1*M n 3) by linarith
 have l:=Ye (n:=n) (by omega);have u:=Ul (n:=n) (by omega);have w:=Kw (n:=n) (by omega);have g:=A3 ((n:ℤ)-18) (by omega);have i:12*(3*(M n 2^2-M n 1*M n 3)-8*M n 2*((n:ℤ)-7))=3*(3*(2*M n 2)^2-2*M n 1*(6*M n 3))-48*(2*M n 2)*((n:ℤ)-7):=(by ring);rw[l,u,w]at i;set x:ℤ:=(n:ℤ)-18;have f:(n:ℤ)=x+18:=(by omega);rw[f]at i
 have y:3*(3*(2*(x+18-3)+(x+18-5)*(x+18-2)+2*(x+18-4)-4)^2 -
  2*(x+18-2)*(3*(x+18-4)*(x+18-1)+(x+18-6)*(x+18-2)*(x+18-1)+3*(x+18-5)*(x+18-2)-12*(x+18-4))) -
  48*(2*(x+18-3)+(x+18-5)*(x+18-2)+2*(x+18-4)-4)*(x+18-7)=
  3*(3*(2*(x+15)+(x+13)*(x+16)+2*(x+14)-4)^2 -
   2*(x+16)*(3*(x+14)*(x+17)+(x+12)*(x+16)*(x+17)+3*(x+13)*(x+16)-12*(x+14))) -
   48*(2*(x+15)+(x+13)*(x+16)+2*(x+14)-4)*(x+11):=by ring
 rw[l,f];linarith only[i,y,g]
lemma Rp {n k:ℕ}(d:18<=n)(b:3<=k)(c:k<=n-6) (a:0<=3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8) - 8*Mpoly_0 n k 8*Fpoly n k 4 1 8) : 8*M n k*F (n-4) (k-1)<=3*(M n k^2-M n (k-1)*M n (k+1)):=by
 set e:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set f:ℤ:=((n+k-8).factorial:ℤ);have g:0< e:=by positivity
 suffices h0:0<=e^2*(3*(M n k^2-M n (k-1)*M n (k+1)) -
  8*M n k*F (n-4) (k-1)) by
  have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos g);linarith
 have h:e^2*(3*(M n k^2-M n (k-1)*M n (k+1)) -
  8*M n k*F (n-4) (k-1))=
  3*((e*M n k)^2-(e*M n (k-1))*(e*M n (k+1))) -
  8*(e*M n k)*(e*F (n-4) (k-1)):=by ring
 rw[h,I8 (s:=8) b (by omega) (by omega) (by omega),I6 (s:=8) (by omega) (by omega) (by omega) (by omega),I9 (s:=8) (by omega) (by omega) (by omega) (by omega),G1 n k 4 1 8 (by omega) (by omega) (by omega) (by omega) (by omega)];have i:3*((f*Mpoly_0 n k 8)^2-(f*Mpoly_m1 n k 8)*(f*Mpoly_p1 n k 8)) -
  8*(f*Mpoly_0 n k 8)*(f*Fpoly n k 4 1 8)=
  f^2*(3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8) -
   8*Mpoly_0 n k 8*Fpoly n k 4 1 8):=by ring
 rw[i];exact mul_nonneg (sq_nonneg _) a
lemma Yr {n k:ℕ}(e:18<=n)(a:3<=k)(d:k<=n-6) (b:0<=3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8) - 5*Mpoly_0 n k 8*Fpoly n k 4 1 8) (c:0<=16*Mpoly_m1 n k 8*Mpoly_p1 n k 8-9*Mpoly_0 n k 8^2) : 5*M n k*F (n-4) (k-1)<=3*(M n k^2-M n (k-1)*M n (k+1))/\ 9*M n k^2<=16*M n (k-1)*M n (k+1):=by
 set f:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set g:ℤ:=((n+k-8).factorial:ℤ);have h:0< f:=(by positivity);have l:=I8 (n:=n) (k:=k) (s:=8) a (by omega) (by omega) (by omega);have m:=I6 (n:=n) (k:=k) (s:=8) (by omega) (by omega) (by omega) (by omega);have p:=I9 (n:=n) (k:=k) (s:=8) (by omega) (by omega) (by omega) (by omega);have q:=G1 n k 4 1 8 (by omega) (by omega) (by omega) (by omega) (by omega);constructor
 . suffices h0:0<=f^2*(3*(M n k^2-M n (k-1)*M n (k+1)) -
    5*M n k*F (n-4) (k-1)) by
    have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos h);linarith
   have i:f^2*(3*(M n k^2-M n (k-1)*M n (k+1)) -
    5*M n k*F (n-4) (k-1))=
    3*((f*M n k)^2-(f*M n (k-1))*(f*M n (k+1))) -
    5*(f*M n k)*(f*F (n-4) (k-1)):=by ring
   rw[i,l,m,p,q];have j:3*((g*Mpoly_0 n k 8)^2-(g*Mpoly_m1 n k 8)*(g*Mpoly_p1 n k 8)) -
    5*(g*Mpoly_0 n k 8)*(g*Fpoly n k 4 1 8)=
    g^2*(3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8) -
     5*Mpoly_0 n k 8*Fpoly n k 4 1 8):=by ring
   rw[j];exact mul_nonneg (sq_nonneg _) b
 . suffices h0:0<=f^2*(16*M n (k-1)*M n (k+1)-9*M n k^2) by
    have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos h);linarith
   have i:f^2*(16*M n (k-1)*M n (k+1)-9*M n k^2)=16*(f*M n (k-1))*(f*M n (k+1))-9*(f*M n k)^2:=(by ring);rw[i,l,m,p];have j:16*(g*Mpoly_m1 n k 8)*(g*Mpoly_p1 n k 8)-9*(g*Mpoly_0 n k 8)^2=g^2*(16*Mpoly_m1 n k 8*Mpoly_p1 n k 8-9*Mpoly_0 n k 8^2):=(by ring);rw[j];exact mul_nonneg (sq_nonneg _) c
lemma Ys {n k:ℕ}(d:18<=n)(b:3<=k)(c:k<=n-6) (a:0<=32*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8^2 - (8*Mpoly_0 n k 8*Fpoly n k 4 1 8-3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8))^2) : (8*M n k*F (n-4) (k-1)-3*(M n k^2-M n (k-1)*M n (k+1)))^2<= 32*M n (k-1)*M n (k+1)*F (n-4) (k-1)^2:=by
 set e:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set f:ℤ:=((n+k-8).factorial:ℤ);have g:0< e:=by positivity
 suffices h0:0<=e^4*(32*M n (k-1)*M n (k+1)*F (n-4) (k-1)^2 -
  (8*M n k*F (n-4) (k-1)-3*(M n k^2-M n (k-1)*M n (k+1)))^2) by
  have:=nonneg_of_mul_nonneg_right h0 (pow_pos g 4);linarith
 have h:e^4*(32*M n (k-1)*M n (k+1)*F (n-4) (k-1)^2 -
  (8*M n k*F (n-4) (k-1)-3*(M n k^2-M n (k-1)*M n (k+1)))^2)=
  32*(e*M n (k-1))*(e*M n (k+1))*(e*F (n-4) (k-1))^2 -
  (8*(e*M n k)*(e*F (n-4) (k-1)) -
   3*((e*M n k)^2-(e*M n (k-1))*(e*M n (k+1))))^2:=by ring
 rw[h,I8 (s:=8) b (by omega) (by omega) (by omega),I6 (s:=8) (by omega) (by omega) (by omega) (by omega),I9 (s:=8) (by omega) (by omega) (by omega) (by omega),G1 n k 4 1 8 (by omega) (by omega) (by omega) (by omega) (by omega)];have i:32*(f*Mpoly_m1 n k 8)*(f*Mpoly_p1 n k 8)*(f*Fpoly n k 4 1 8)^2 -
  (8*(f*Mpoly_0 n k 8)*(f*Fpoly n k 4 1 8) -
   3*((f*Mpoly_0 n k 8)^2-(f*Mpoly_m1 n k 8)*(f*Mpoly_p1 n k 8)))^2=
  f^4*(32*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8^2 -
   (8*Mpoly_0 n k 8*Fpoly n k 4 1 8-3*(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8))^2):=by ring
 rw[i];exact mul_nonneg (by positivity) a
lemma H9 {n k:ℕ}(b a:ℤ)(g:18<=n)(e:3<=k)(f:k<=n-6) (c:0<=4*Mpoly_m1 n k 8*Mpoly_p1 n k 8*b-Mpoly_0 n k 8^2*a) (d:0<=(Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8)* (36*Mpoly_0 n k 8-64*Fpoly n k 4 1 8)*a - 64*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8*(a-b)) : M n k^2*a<=4*M n (k-1)*M n (k+1)*b/\ 64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(a-b)<= (M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*a:=by
 set h:ℤ:=((k+1).factorial:ℤ)*((n-2).factorial:ℤ);set i:ℤ:=((n+k-8).factorial:ℤ);have j:0< h:=(by positivity);have p:=I8 (n:=n) (k:=k) (s:=8) e (by omega) (by omega) (by omega);have q:=I6 (n:=n) (k:=k) (s:=8) (by omega) (by omega) (by omega) (by omega);have r:=I9 (n:=n) (k:=k) (s:=8) (by omega) (by omega) (by omega) (by omega);have t:=G1 n k 4 1 8 (by omega) (by omega) (by omega) (by omega) (by omega);constructor
 . suffices h0:0<=h^2*(4*M n (k-1)*M n (k+1)*b-M n k^2*a) by
    have:=nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos j);linarith
   have l:h^2*(4*M n (k-1)*M n (k+1)*b-M n k^2*a)=4*(h*M n (k-1))*(h*M n (k+1))*b-(h*M n k)^2*a:=(by ring);rw[l,p,q,r];have m:4*(i*Mpoly_m1 n k 8)*(i*Mpoly_p1 n k 8)*b -
    (i*Mpoly_0 n k 8)^2*a=
    i^2*(4*Mpoly_m1 n k 8*Mpoly_p1 n k 8*b-Mpoly_0 n k 8^2*a):=by ring
   rw[m];exact mul_nonneg (sq_nonneg _) c
 . suffices h0:0<=h^3*((M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*a -
    64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(a-b)) by
    have:=nonneg_of_mul_nonneg_right h0 (pow_pos j 3);linarith
   have l:h^3*((M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*a -
    64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(a-b))=
    ((h*M n k)^2-(h*M n (k-1))*(h*M n (k+1)))*
    (36*(h*M n k)-64*(h*F (n-4) (k-1)))*a -
    64*(h*M n (k-1))*(h*M n (k+1))*(h*F (n-4) (k-1))*(a-b):=by ring
   rw[l,p,q,r,t];have m:((i*Mpoly_0 n k 8)^2-(i*Mpoly_m1 n k 8)*(i*Mpoly_p1 n k 8))*(36*(i*Mpoly_0 n k 8)-64*(i*Fpoly n k 4 1 8))*a -
    64*(i*Mpoly_m1 n k 8)*(i*Mpoly_p1 n k 8)*(i*Fpoly n k 4 1 8)*(a-b)=
    i^3*((Mpoly_0 n k 8^2-Mpoly_m1 n k 8*Mpoly_p1 n k 8)*(36*Mpoly_0 n k 8-64*Fpoly n k 4 1 8)*a -
     64*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8*(a-b)):=by ring
   rw[m];exact mul_nonneg (by positivity) d
lemma Re (u w:ℕ->ℤ)(m mp D:ℕ) (e:∀ i,0<=u i) (f:∀ j,0<=w j) (a:∀ i,m< i->u i=0) (b:∀ j,mp< j->w j=0) (c:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (d:∀ j< mp,((j+1:ℕ):ℤ)*((2*mp-j:ℕ):ℤ)*w (j+1)= ((j+2:ℕ):ℤ)*((mp-j:ℕ):ℤ)*w j) (k:4<=D) (g:2*D<3*m) (h:m<=mp) (l:2*D<=mp) : (((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) - 5*((D+2:ℕ):ℤ)^2)*(∑ p∈range (D+1),u p*w (D-p))^2<= ((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)* (∑ p∈range D,u p*w (D-1 - p))* (∑ p∈range (D+2),u p*w (D+1-p)):=by
 have y:=H8 u w m mp D e f a b c d k g h l;set n:Q:=G (D+2)^2*G (m+mp+7);have q:0< n:=by dsimp only[n];positivity
 have r:=mul_le_mul_of_nonneg_left y q.le
 have s:n*((1-15/G (D+2)^2-5/G (m+mp+7))*(∑ p∈range (D+1),(u p:Q)*(w (D-p):Q))^2)=((((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) -
  5*((D+2:ℕ):ℤ)^2)*(∑ p∈range (D+1),u p*w (D-p))^2:ℤ):=by
  dsimp only[n];have t:G (D+2) ≠ 0:=(by positivity);have x:G (m+mp+7) ≠ 0:=(by positivity);push_cast;field_simp[t,x]
 have v:n*((∑ p∈range (D+2),(u p:Q)*(w (D+1-p):Q))*(∑ p∈range D,(u p:Q)*(w (D-1 - p):Q)))=(((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)*(∑ p∈range D,u p*w (D-1 - p))*(∑ p∈range (D+2),u p*w (D+1-p)):ℤ):=by
  dsimp only[n];push_cast;ring
 rw[s,v]at r;exact_mod_cast r
lemma V6 (u w:ℕ->ℤ)(m mp D:ℕ) (h:4<=D) (g:m<=mp) (k:2*D<=m+mp) (e:∀ i,0<=u i) (a:∀ i,m< i->u i=0) (c:∀ i< m,((i+1:ℕ):ℤ)*((2*m-i:ℕ):ℤ)*u (i+1)= ((i+2:ℕ):ℤ)*((m-i:ℕ):ℤ)*u i) (f:∀ j,0<=w j) (d:∀ j,mp< j->w j=0) (b:∀ j< mp,((j+1:ℕ):ℤ)*((2*mp-j:ℕ):ℤ)*w (j+1)= ((j+2:ℕ):ℤ)*((mp-j:ℕ):ℤ)*w j) : (((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)-15*((m+mp+7:ℕ):ℤ) - 5*((D+2:ℕ):ℤ)^2)*(∑ p∈range (D+1),u p*w (D-p))^2<= ((D+2:ℕ):ℤ)^2*((m+mp+7:ℕ):ℤ)* (∑ p∈range D,u p*w (D-1 - p))* (∑ p∈range (D+2),u p*w (D+1-p)):=by
 by_cases hR1:3*m<=2*D
 . exact Hi u w m mp D h g k hR1 e a f b
 . push Not at hR1
   by_cases hR2a:mp<2*D
   . exact H7 u w m mp D h g k hR1 hR2a e a c f d b
   . push Not at hR2a;exact Re u w m mp D e f a d c b h hR1 g hR2a
lemma Ka (m mp t:ℕ)(a:t<=m+mp) : P (m+mp+6) (m+3) (m+mp-t)= ∑ p∈range (t+1), (if p<=m then F (m+3) (m-p) else 0)* (if t-p<=mp then F (mp+3) (mp-(t-p)) else 0):=by
 unfold P;rw[show m+mp+6-(m+3)=mp+3 by omega];refine sum_bij_ne_zero (fun i _ _=> m-i) ?_ ?_ ?_ ?_
 . intro i hi hnz;rw[mem_range]at hi ⊢;have b:i<=m:=by
    by_contra h;push Not at h;exact hnz (by rw[G4 (by omega) (by omega),zero_mul])
   have c:m+mp-t - i<=mp:=by
    by_contra h;push Not at h;exact hnz (by rw[G4 (v:=mp+3) (by omega) (by omega),mul_zero])
   omega
 . intro i1 _ hnz1 i2 _ hnz2 h;have f:i1<=m:=by
    by_contra hc;push Not at hc;exact hnz1 (by rw[G4 (by omega) (by omega),zero_mul])
   have g:i2<=m:=by
    by_contra hc;push Not at hc;exact hnz2 (by rw[G4 (by omega) (by omega),zero_mul])
   omega
 . intro p hp hnz;rw[mem_range]at hp;have d:p<=m:=by
    by_contra h;push Not at h;exact hnz (by simp[show ¬ p<=m by omega])
   have e:t-p<=mp:=by
    by_contra h;push Not at h;exact hnz (by simp[show ¬ t-p<=mp by omega])
   refine ⟨m-p,mem_range.mpr (by omega),?_,by omega⟩;have e1:m+mp-t - (m-p)=mp-(t-p):=(by omega);rw[e1];simpa only[d,e,↓reduceIte] using hnz
 . intro i hi hnz;rw[mem_range]at hi;have b:i<=m:=by
    by_contra h;push Not at h;exact hnz (by rw[G4 (by omega) (by omega),zero_mul])
   have c:m+mp-t - i<=mp:=by
    by_contra h;push Not at h;exact hnz (by rw[G4 (v:=mp+3) (by omega) (by omega),mul_zero])
   have e1:m-(m-i)=i:=(by omega);have e2:mp-(t-(m-i))=m+mp-t - i:=(by omega);simp only[show m-i<=m by omega,show t-(m-i)<=mp by omega,↓reduceIte,e1,e2]
theorem Bo {n j k:ℕ}(c:18<=n)(l:3<=j)(e:2*j<=n)(d:1<=k)(i:k<=n-5) : 8*M n k*shift (P (n-1) j) 1 k<= 3*(M n k^2-M n (k-1)*M n (k+1))+ 4*(M n (k-1)*shift (P (n-1) j) 1 (k+1)+ M n (k+1)*shift (P (n-1) j) 1 (k-1)):=by
 by_cases htop:k=n-5
 . subst htop;have gc:shift (P (n-1) j) 1 (n-5)=0:=by
    unfold shift;simp only[show 1<=n-5 by omega,↓reduceIte];exact Ix (n:=n-1) (j:=j) (r:=n-5 - 1) l (by omega) (by omega)
   rw[gc,mul_zero];have hz:=M_log_concave c (k:=n-5) (by omega) le_rfl;have gd:=Go (n:=n) (k:=n-5 - 1) (by omega) (by omega);have ge:=Go (n:=n) (k:=n-5+1) (by omega) (by omega);have gf:0<=shift (P (n-1) j) 1 (n-5+1):=by unfold shift;split_ifs;exact J1 _ _ _;rfl
   have hA0':0<=shift (P (n-1) j) 1 (n-5 - 1):=by unfold shift;split_ifs;exact J1 _ _ _;rfl
   nlinarith [mul_nonneg gd gf,mul_nonneg ge hA0']
 by_cases hk_1:k=1
 . subst hk_1;exact Ap c
 by_cases hk_2:k=2
 . subst hk_2;exact Aq c l e
 have ht:3<=k:=(by omega);have hc:k<=n-6:=(by omega);have y:0<=M n (k-1):=Go (by omega) (by omega);have h7:0<=M n k:=Go (by omega) (by omega);have z:0<=M n (k+1):=Go (by omega) (by omega);have hz:0<=M n k^2-M n (k-1)*M n (k+1):=M_log_concave c d i;set j':ℕ:=min j (n-1 - j);have g8:3<=j':=by dsimp only[j'];omega
 have gb:j'<=n-1 - j':=by dsimp only[j'];omega
 have h2:∀ r,P (n-1) j r=P (n-1) j' r:=by
  intro r;dsimp only[j']
  by_cases hle:j<=n-1 - j
  . rw[min_eq_left hle]
  . rw[min_eq_right (by omega)];exact Ss (n-1) j r (by omega)
 have g3:shift (P (n-1) j) 1 (k-1)=P (n-1) j' (k-2):=by
  unfold shift;simp only[show 1<=k-1 by omega,↓reduceIte,show k-1 - 1=k-2 by omega];exact h2 _
 have g4:shift (P (n-1) j) 1 k=P (n-1) j' (k-1):=by
  unfold shift;simp only[d,↓reduceIte];exact h2 _
 have g5:shift (P (n-1) j) 1 (k+1)=P (n-1) j' k:=by
  unfold shift;simp only[show 1<=k+1 by omega,↓reduceIte,show k+1-1=k by omega];exact h2 _
 rw[g3,g4,g5];have h0:0<=P (n-1) j' (k-2):=J1 _ _ _;have h8:0<=P (n-1) j' (k-1):=J1 _ _ _;have h1:0<=P (n-1) j' k:=J1 _ _ _;have hu:P (n-1) j' (k-1)<=F (n-4) (k-1):=by
  have h:=Ar (n:=n-1) (j:=j') (r:=k-1) g8 (by omega);rwa[show n-1 - 3=n-4 by omega]at h
 set m:ℕ:=j'-3;set mp:ℕ:=n-1 - j'-3;set D:ℕ:=n-6 - k;have hl:m<=mp:=by dsimp only[m,mp];omega
 have gg:m+mp=n-7:=by dsimp only[m,mp];omega
 have g0:m+mp+7=n:=(by omega);have hg:m+mp+6=n-1:=(by omega);have h9:m+3=j':=by dsimp only[m];omega
 by_cases hD0:D=0
 . have g9:8*M n k*F (n-4) (k-1)<=3*(M n k^2-M n (k-1)*M n (k+1)):=by
    refine Rp c ht hc ?_;set x:ℤ:=(n:ℤ)-18;rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=x+12 by omega];exact A5 x (by omega)
   nlinarith [mul_le_mul_of_nonneg_left hu (by linarith:(0:ℤ)<=8*M n k),mul_nonneg y h1,mul_nonneg z h0]
 by_cases hD1:D=1
 . have g9:8*M n k*F (n-4) (k-1)<=3*(M n k^2-M n (k-1)*M n (k+1)):=by
    refine Rp c ht hc ?_;set x:ℤ:=(n:ℤ)-18;rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=x+11 by omega];exact A6 x (by omega)
   nlinarith [mul_le_mul_of_nonneg_left hu (by linarith:(0:ℤ)<=8*M n k),mul_nonneg y h1,mul_nonneg z h0]
 have g6:2<=D:=(by omega);set u:ℕ->ℤ:=fun p=> if p<=m then F (m+3) (m-p) else 0;set w:ℕ->ℤ:=fun q=> if q<=mp then F (mp+3) (mp-q) else 0;have hv:∀ p,0<=u p:=fun p=> by dsimp only[u];split_ifs;exact Gd _ _;rfl
 have hw:∀ q,0<=w q:=fun q=> by dsimp only[w];split_ifs;exact Gd _ _;rfl
 have hd:∀ p,m< p->u p=0:=fun p hp=> by dsimp only[u];rw[if_neg (by omega)]
 have hm:∀ q,mp< q->w q=0:=fun q hq=> by dsimp only[w];rw[if_neg (by omega)]
 have he:∀ p< m,((p+1:ℕ):ℤ)*((2*m-p:ℕ):ℤ)*u (p+1)=((p+2:ℕ):ℤ)*((m-p:ℕ):ℤ)*u p:=by
  intro p hp;dsimp only[u];simp only[show p+1<=m by omega,show p<=m by omega,↓reduceIte,show m-(p+1)=m-p - 1 by omega];exact I5 m p hp
 have hf:∀ q< mp,((q+1:ℕ):ℤ)*((2*mp-q:ℕ):ℤ)*w (q+1)=((q+2:ℕ):ℤ)*((mp-q:ℕ):ℤ)*w q:=by
  intro q hq;dsimp only[w];simp only[show q+1<=mp by omega,show q<=mp by omega,↓reduceIte,show mp-(q+1)=mp-q - 1 by omega];exact I5 mp q hq
 have h4:P (n-1) j' (k-2)=∑ p∈range (D+2),u p*w (D+1-p):=by
  rw[<- hg,<- h9,show k-2=m+mp-(D+1) by omega];exact Ka m mp (D+1) (by omega)
 have h5:P (n-1) j' (k-1)=∑ p∈range (D+1),u p*w (D-p):=by
  rw[<- hg,<- h9,show k-1=m+mp-D by omega];exact Ka m mp D (by omega)
 have h6:P (n-1) j' k=∑ p∈range D,u p*w (D-1 - p):=by
  rw[<- hg,<- h9,show k=m+mp-(D-1) by omega];have h:=Ka m mp (D-1) (by omega);rwa[show D-1+1=D by omega]at h
 by_cases hD23:D<=3
 . have v:=Y3 u w m mp D g6 hD23 hl (by omega) hv hd he hw hf;have hh:P (n-1) j' (k-1)^2<=2*(P (n-1) j' (k-2)*P (n-1) j' k):=by
    rw[h4,h5,h6]
    calc (∑ p∈range (D+1),u p*w (D-p))^2
          <=2*(∑ p∈range D,u p*w (D-1 - p))*(∑ p∈range (D+2),u p*w (D+1-p)):=v
     _=2*((∑ p∈range (D+2),u p*w (D+1-p))*(∑ p∈range D,u p*w (D-1 - p))):=by ring
   have g7:(8*M n k*F (n-4) (k-1)-3*(M n k^2-M n (k-1)*M n (k+1)))^2<=32*M n (k-1)*M n (k+1)*F (n-4) (k-1)^2:=by
    refine Ys c ht hc ?_;set x:ℤ:=(n:ℤ)-18
    by_cases hD2:D=2
    . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=x+10 by omega];exact A7 x (by omega)
    . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=x+9 by omega];exact A8 x (by omega)
   exact Xj _ _ _ _ _ _ _ y z h0 h8 h1 hu hz g7 hh
 set f:ℕ->ℤ:=fun a=> F (m+3) a;set g:ℕ->ℤ:=fun b=> F (mp+3) b;have g1:∀ a,0<=f a:=fun a=> Gd _ _;have g2:∀ b,0<=g b:=fun b=> Gd _ _;have ho:∀ a,m< a->f a=0:=fun a ha=> G4 (by omega) (by omega);have hr:∀ a< m,((m+1-a:ℕ):ℤ)*((a+1:ℕ):ℤ)*f (a+1)=((m-a:ℕ):ℤ)*((m+a+1:ℕ):ℤ)*f a:=fun a ha=> I1 m a ha;have hs:∀ b< mp,((mp+1-b:ℕ):ℤ)*((b+1:ℕ):ℤ)*g (b+1)=((mp-b:ℕ):ℤ)*((mp+b+1:ℕ):ℤ)*g b:=fun b hb=> I1 mp b hb;have h3:∀ r,P (n-1) j' r=∑ a∈range (r+1),f a*g (r-a):=by
  intro r;unfold P;dsimp only[f,g];rw[h9,show n-1 - j'=mp+3 by dsimp only[mp];omega]
 by_cases hk34:k<=4
 . set r:ℕ:=k-1;have v:=Y0 f g m mp r (by omega) (by omega) hl (by omega) g1 ho hr g2 hs;have hh:P (n-1) j' (k-1)^2<=4*(P (n-1) j' (k-2)*P (n-1) j' k):=by
    rw[h3 (k-1),h3 (k-2),h3 k];rw[show k-1=r from rfl,show k-2=r-1 by omega,show k=r+1 by omega,show r-1+1=r by omega];rwa[mul_assoc]at v
   have hy:5*M n k*F (n-4) (k-1)<=3*(M n k^2-M n (k-1)*M n (k+1))/\9*M n k^2<=16*M n (k-1)*M n (k+1):=by
    refine Yr c ht hc ?_ ?_
    . set x:ℤ:=(n:ℤ)-18
      by_cases hk3':k=3
      . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=3 by omega];exact Xw x (by omega)
      . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=4 by omega];exact Xy x (by omega)
    . set x:ℤ:=(n:ℤ)-18
      by_cases hk3':k=3
      . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=3 by omega];exact Xx x (by omega)
      . rw[show (n:ℤ)=x+18 by omega,show (k:ℤ)=4 by omega];exact Xz x (by omega)
   exact Xi _ _ _ _ _ _ _ y h7 z h0 h1 hu hy.1 hy.2 hh
 have gh:5<=k:=(by omega);have ga:4<=D:=by omega
 by_cases hD_eq4:D=4
 ·
  have v:=V6 u w m mp D ga hl (by omega) hv hd he hw hm hf;set s:ℤ:=36*(n:ℤ);set t:ℤ:=36*(n:ℤ)-(15*(n:ℤ)+180);have hh:t*P (n-1) j' (k-1)^2<=s*(P (n-1) j' (k-2)*P (n-1) j' k):=by
   rw[h4,h5,h6];rw[g0]at v;have hi:t=((D+2:ℕ):ℤ)^2*(n:ℤ)-15*(n:ℤ)-5*((D+2:ℕ):ℤ)^2:=by
    dsimp only[t];rw[hD_eq4];push_cast;ring
   have hk:s=((D+2:ℕ):ℤ)^2*(n:ℤ):=by
    dsimp only[s];rw[hD_eq4];push_cast;ring
   rw[hi,hk]
   calc _<=((D+2:ℕ):ℤ)^2*(n:ℤ)*(∑ p∈range D,u p*w (D-1 - p))*(∑ p∈range (D+2),u p*w (D+1-p)):=v
    _=_:=by ring
  have hW:M n k^2*s<=4*M n (k-1)*M n (k+1)*t/\64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(s-t)<=(M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*s:=by
   refine H9 t s c ht hc ?_ ?_
   . set b:ℤ:=(n:ℤ)-18;dsimp only[t,s];rw[show (n:ℤ)=b+18 by omega,show (k:ℤ)=b+8 by omega];exact Rs b (by omega)
   . set b:ℤ:=(n:ℤ)-18;have hx:s-t=15*(b+18)+180:=by dsimp only[t,s];omega
     rw[hx];dsimp only[s];rw[show (n:ℤ)=b+18 by omega,show (k:ℤ)=b+8 by omega];exact Rt b (by omega)
  exact Js _ _ _ _ _ _ _ t s y h7 z h0 h8 h1 hu hz
   (by dsimp only[s];positivity) hh hW.1 hW.2
 . have gi:5<=D:=by omega
   by_cases hleft:k<=D
   ·
    set r:ℕ:=k-1;have v:=Y4 f g m mp r (by omega) hl (by omega) g1 ho hr g2 hs;set s:ℤ:=(k:ℤ);set t:ℤ:=(k:ℤ)-2;have hh:t*P (n-1) j' (k-1)^2<=s*(P (n-1) j' (k-2)*P (n-1) j' k):=by
     rw[h3 (k-1),h3 (k-2),h3 k];rw[show k-1=r from rfl,show k-2=r-1 by omega,show k=r+1 by omega,show r-1+1=r by omega];have e1:((r-1:ℕ):ℤ)=t:=by dsimp only[t,r];omega
     have e2:((r+1:ℕ):ℤ)=s:=by dsimp only[s,r];omega
     rw[e1,e2,mul_assoc]at v;exact v
    have hW:M n k^2*s<=4*M n (k-1)*M n (k+1)*t/\64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(s-t)<=(M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*s:=by
     refine H9 t s c ht hc ?_ ?_
     . set a:ℤ:=(k:ℤ)-5;set b:ℤ:=(D:ℤ)-(k:ℤ);rw[show t=a+3 by dsimp only[t];omega,show s=a+5 by dsimp only[s];omega,show (n:ℤ)=2*a+b+16 by omega,show (k:ℤ)=a+5 by omega];exact Su a b (by omega) (by omega)
     . set a:ℤ:=(k:ℤ)-5;set b:ℤ:=(D:ℤ)-(k:ℤ);have hx:s-t=2:=by dsimp only[t,s];omega
       rw[hx,show 64*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8*2=128*Mpoly_m1 n k 8*Mpoly_p1 n k 8*Fpoly n k 4 1 8 by ring];rw[show s=a+5 by dsimp only[s];omega,show (n:ℤ)=2*a+b+16 by omega,show (k:ℤ)=a+5 by omega];exact Sv a b (by omega) (by omega)
    exact Js _ _ _ _ _ _ _ t s y h7 z h0 h8 h1 hu hz
     (by dsimp only[s];omega) hh hW.1 hW.2
   ·
    have v:=V6 u w m mp D ga hl (by omega) hv hd he hw hm hf;set s:ℤ:=((D:ℤ)+2)^2*(n:ℤ);set t:ℤ:=((D:ℤ)+2)^2*(n:ℤ)-(15*(n:ℤ)+5*((D:ℤ)+2)^2);have hh:t*P (n-1) j' (k-1)^2<=s*(P (n-1) j' (k-2)*P (n-1) j' k):=by
     rw[h4,h5,h6];rw[g0]at v;have hi:t=((D+2:ℕ):ℤ)^2*(n:ℤ)-15*(n:ℤ)-5*((D+2:ℕ):ℤ)^2:=by
      dsimp only[t];push_cast;ring
     have hk:s=((D+2:ℕ):ℤ)^2*(n:ℤ):=by
      dsimp only[s];push_cast;ring
     rw[hi,hk]
     calc _<=((D+2:ℕ):ℤ)^2*(n:ℤ)*(∑ p∈range D,u p*w (D-1 - p))*(∑ p∈range (D+2),u p*w (D+1-p)):=v
      _=_:=by ring
    have hW:M n k^2*s<=4*M n (k-1)*M n (k+1)*t/\64*M n (k-1)*M n (k+1)*F (n-4) (k-1)*(s-t)<=(M n k^2-M n (k-1)*M n (k+1))*(36*M n k-64*F (n-4) (k-1))*s:=by
     refine H9 t s c ht hc ?_ ?_
     . set a:ℤ:=(D:ℤ)-5;set b:ℤ:=(k:ℤ)-(D:ℤ)-1
       rw[show t=(a+7)^2*(2*a+b+17)-(15*(2*a+b+17)+5*(a+7)^2) by
        dsimp only[t];rw[show (D:ℤ)=a+5 by omega,show (n:ℤ)=2*a+b+17 by omega];ring,
        show s=(a+7)^2*(2*a+b+17) by
         dsimp only[s];rw[show (D:ℤ)=a+5 by omega,show (n:ℤ)=2*a+b+17 by omega];ring,
        show (n:ℤ)=2*a+b+17 by omega,
        show (k:ℤ)=a+b+6 by omega]
       exact Rq a b (by omega) (by omega)
     . set a:ℤ:=(D:ℤ)-5;set b:ℤ:=(k:ℤ)-(D:ℤ)-1
       rw[show s-t=15*(2*a+b+17)+5*(a+7)^2 by
        dsimp only[t,s];rw[show (D:ℤ)=a+5 by omega,show (n:ℤ)=2*a+b+17 by omega];ring,
        show s=(a+7)^2*(2*a+b+17) by
         dsimp only[s];rw[show (D:ℤ)=a+5 by omega,show (n:ℤ)=2*a+b+17 by omega];ring,
        show (n:ℤ)=2*a+b+17 by omega,
        show (k:ℤ)=a+b+6 by omega]
       exact Rr a b (by omega) (by omega)
    exact Js _ _ _ _ _ _ _ t s y h7 z h0 h8 h1 hu hz
     (by dsimp only[s];positivity) hh hW.1 hW.2
theorem N_log_concave {n j k:ℕ}(hn:3<=n)(hk:1<=k)(hj1:2<=j)(hj2:j+2<=n) : N n j (k-1)*N n j (k+1)<=N n j k^2:=by
 have g:4<=n:=by omega
 by_cases hhi:n-2<=k
 . rw[Hx (k:=k+1) g hj1 hj2 (by omega),mul_zero];exact sq_nonneg _
 suffices hsym:∀ j':ℕ,2<=j'->2*j'<=n->N n j' (k-1)*N n j' (k+1)<=N n j' k^2 by
  by_cases h2j:2*j<=n
  . exact hsym j hj1 h2j
  . rw[Yf n j (k-1) (by omega),Yf n j (k+1) (by omega),Yf n j k (by omega)];exact hsym (n-j) (by omega) (by omega)
 intro j' hj'1 h2j'
 by_cases hn17:n<=17
 . exact Yu n (mem_Icc.mpr ⟨hn,hn17⟩) k (mem_Icc.mpr ⟨hk,by omega⟩)
    j' (mem_Icc.mpr ⟨hj'1,by omega⟩)
 have a:18<=n:=by omega
 by_cases hj'2:j'=2
 . subst hj'2;exact Bm a hk (by omega)
 have b:3<=j':=by omega
 by_cases hkn3:k=n-3
 . subst hkn3;exact Al a b h2j'
 by_cases hkn4:k=n-4
 . subst hkn4;exact Am a b h2j'
 have c:k<=n-5:=(by omega);have t:=Bz (by omega) b h2j' hk c;have u:=Ba a b h2j' hk c;have x:=Bo a b h2j' hk c;have h:0<=M n k:=Go (by omega) (by omega);have i:0<=C (n-j'-3)*shift (F j') (n-j'-1) k:=by
  refine mul_nonneg (Ie _) ?_;unfold shift;split_ifs;exact Gd _ _;rfl
 have v:0<=M n k*(C (n-j'-3)*shift (F j') (n-j'-1) k):=mul_nonneg h i;rw[D1Δ,D1Δ,D1Δ];simp only[Δ_eq_sub (by omega:j'+3<=n)]at t ⊢;set d:ℤ:=M n (k-1);set e:ℤ:=M n k;set f:ℤ:=M n (k+1);set l:ℤ:=shift (P (n-1) j') 1 (k-1);set m:ℤ:=shift (P (n-1) j') 1 k;set p:ℤ:=shift (P (n-1) j') 1 (k+1);set q:ℤ:=C (n-j'-3)*shift (F j') (n-j'-1) (k-1);set r:ℤ:=C (n-j'-3)*shift (F j') (n-j'-1) k;set s:ℤ:=C (n-j'-3)*shift (F j') (n-j'-1) (k+1);have w:4*((e-(m-r))^2-(d-(l-q))*(f-(p-s)))=4*((m-r)^2-(l-q)*(p-s))+8*(e*r)+((e^2-d*f)-4*(d*s+f*q))+(3*(e^2-d*f)+4*(d*p+f*l)-8*e*m):=(by ring);linarith
end OMA.P_mo_511219_R1_H3
theorem OMA.solution : OMA.R_mo_511219_R1.H3 := by
 intro n hn k hk
 exact ⟨OMA.P_mo_511219_R1_H3.F_log_concave hn hk,fun j hj1 hj2 => OMA.P_mo_511219_R1_H3.N_log_concave hn hk hj1 hj2⟩

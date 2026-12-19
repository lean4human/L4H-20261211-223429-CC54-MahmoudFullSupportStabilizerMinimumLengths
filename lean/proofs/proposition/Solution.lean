import Target
/- Adapted from ElonSG's ECB9 proof, CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
https://github.com/lean4human/L4H-20261211-223400-ECB9-MahmoudQuantumExtensionExactMinimumLength/blob/60299ad6c6e32997003bdab374f58cfac248b100/lean/proofs/proposition/Solution.lean
Here the codes have full support and we also consider equivalence of the whole images. -/
open Finset
variable {F : Type} [Field F] {U : Type} [AddCommGroup U]
abbrev EL (F : Type) := F × F
abbrev EW (F : Type) (n : ℕ) := Fin n → EL F
noncomputable def ed (x y : EL F) := x.1*y.2-y.1*x.2
noncomputable def eMat (a b c d : F) (x : EL F) : EL F := (a*x.1+b*x.2,c*x.1+d*x.2)
noncomputable def ek (A B : U →+ EL F) := ∀ x, A x = 0 ↔ B x = 0
noncomputable def fit (A B : U →+ EL F) :=
  ∃ a b c d : F, a*d-b*c = 1 ∧ ∀ x, B x = eMat a b c d (A x)

lemma ed_map (a b c d : F) (h : a*d-b*c = 1) (x y : EL F) :
    ed (eMat a b c d x) (eMat a b c d y) = ed x y := by
  simp only [ed, eMat]
  linear_combination (x.1*y.2-y.1*x.2)*h

lemma ed_comp {u v u' v' : EL F} (h : ed u v ≠ 0) (e : ed u v = ed u' v') :
    ∃ a b c d : F, a*d-b*c = 1 ∧ ∀ x : EL F,
      eMat a b c d x =
        (ed x v / ed u v) • u' + (ed u x / ed u v) • v' := by
  refine ⟨(u'.1*v.2-v'.1*u.2)/ed u v, (v'.1*u.1-u'.1*v.1)/ed u v,
          (u'.2*v.2-v'.2*u.2)/ed u v, (v'.2*u.1-u'.2*v.1)/ed u v, ?_, ?_⟩
  · field_simp
    unfold ed at *
    linear_combination -(u.1*v.2-v.1*u.2)*e
  · intro x
    ext <;> simp only [eMat, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      <;> field_simp <;> unfold ed <;> ring

lemma ed_expand {u v : EL F} (h : ed u v ≠ 0) (x : EL F) :
    (ed x v / ed u v) • u + (ed u x / ed u v) • v = x := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp <;> unfold ed <;> ring

lemma ed_perp {u : EL F} (h : u ≠ 0) : ∃ v, ed u v = 1 := by
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun he => h (Prod.ext hx he)
    exact ⟨(-u.2⁻¹,0),by simp [ed,hy]⟩
  exact ⟨(0,u.1⁻¹),by simp [ed,hx]⟩

lemma ek_mul (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B) (u x : U) (a : F)
    (h : A x = a • A u) : B x = a • B u := by
  obtain ⟨k,rfl⟩ := hp a
  have hz : A (x - k • u) = 0 := by
    rw [map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul F, h, sub_self]
  have he := (hk _).mp hz
  rw [map_sub, map_nsmul, sub_eq_zero] at he
  rwa [Nat.cast_smul_eq_nsmul]

lemma ek_zero (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B) (u x : U) (h : ed (A u) (A x) = 0) :
    ed (B u) (B x) = 0 := by
  by_cases hu : A u = 0
  · simp [ed,(hk u).mp hu]
  obtain ⟨v,hv⟩ := ed_perp hu
  have hz := (ed_expand (show ed (A u) v ≠ 0 by rw [hv]; exact one_ne_zero) (A x)).symm
  rw [h, zero_div, zero_smul, add_zero] at hz
  rw [ek_mul hp hk u x _ hz]
  simp [ed]
  ring

lemma fit_of_ed (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B)
    (he : ∀ u x, ed (A u) (A x) = ed (B u) (B x)) : fit A B := by
  by_cases h : ∃ u v, ed (A u) (A v) ≠ 0
  · obtain ⟨u,v,hv⟩ := h
    obtain ⟨a,b,c,d,h1,hm⟩ := ed_comp hv (he u v)
    refine ⟨a,b,c,d,h1,fun x => ?_⟩
    rw [hm, he x v, he u v, he u x, ed_expand ((he u v) ▸ hv)]
  push Not at h
  by_cases h0 : ∀ x, A x = 0
  · exact ⟨1,0,0,1,by simp,fun x => by simp [eMat,(hk x).mp (h0 x),h0]; rfl⟩
  push Not at h0
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := ed_perp hu
  obtain ⟨w,hw⟩ := ed_perp (mt (hk u).mpr hu)
  have hn : ed (A u) v ≠ 0 := hv ▸ one_ne_zero
  obtain ⟨a,b,c,d,h1,hm⟩ := ed_comp hn (hv.trans hw.symm)
  refine ⟨a,b,c,d,h1,fun x => ?_⟩
  have hx := (ed_expand hn (A x)).symm
  rw [h, zero_div, zero_smul, add_zero] at hx
  rw [hm,h,zero_div,zero_smul,add_zero]
  exact ek_mul hp hk u x _ hx

noncomputable def ew {n : ℕ} (x : EW F n) := Nat.card {i // x i ≠ 0}

open Classical in
lemma ew_sum {n : ℕ} (x : EW F n) :
    ew x = ∑ i, if x i = 0 then 0 else 1 := by
  simp [ew, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

-- If two coordinates differ at one word, addition forces the opposite matching.
open Classical in
lemma cross_aux (A B C D : U →+ EL F)
    (hw : ∀ x, (if A x = 0 then 0 else 1 : ℕ) + (if B x = 0 then 0 else 1) =
      (if C x = 0 then 0 else 1) + (if D x = 0 then 0 else 1))
    {u : U} (ha : A u = 0) (hc : C u ≠ 0) : ek A D := by
  have hu := hw u
  simp only [ha,hc,ite_true,ite_false] at hu
  have hb : B u ≠ 0 := by intro h; simp [h] at hu; split_ifs at hu; omega
  have hd : D u = 0 := by by_contra h; simp [h,hb] at hu
  intro v
  have hv := hw v
  have hs := hw (u+v)
  rw [map_add,map_add,map_add,map_add,ha,hd,zero_add,zero_add] at hs
  constructor
  · intro h
    by_contra h'
    have hz : C v = 0 := by by_contra hn; simp [h,h',hn] at hv; split_ifs at hv; omega
    simp [h,h',hz,hc] at hs; split_ifs at hs; omega
  · intro h
    by_contra h'
    have hz : B v = 0 := by by_contra hn; simp [h,h',hn] at hv; split_ifs at hv; omega
    simp [h,h',hz,hb] at hs; split_ifs at hs; omega

open Classical in
lemma cross (A B C D : U →+ EL F)
    (hw : ∀ x, (if A x = 0 then 0 else 1 : ℕ) + (if B x = 0 then 0 else 1) =
      (if C x = 0 then 0 else 1) + (if D x = 0 then 0 else 1)) :
    (ek A C ∧ ek B D) ∨ (ek A D ∧ ek B C) := by
  by_cases he : ek A C
  · left
    refine ⟨he,fun x => ?_⟩
    have h := hw x
    simp only [he x, Nat.add_left_cancel_iff] at h
    split_ifs at h <;> first | omega | tauto
  right
  have hr : ek A D ∨ ek B C := by
    unfold ek at he
    push Not at he
    obtain ⟨u,hu⟩ := he
    by_cases ha : A u = 0
    · exact Or.inl (cross_aux A B C D hw ha (by tauto))
    · have h := cross_aux C D A B (fun x => (hw x).symm) (show C u = 0 by tauto) ha
      exact Or.inr fun x => (h x).symm
  rcases hr with h|h
  · refine ⟨h,fun x => ?_⟩
    have g := hw x
    simp only [h x] at g
    rw [Nat.add_comm _ (if D x = 0 then 0 else 1),Nat.add_left_cancel_iff] at g
    split_ifs at g <;> first | omega | tauto
  · refine ⟨fun x => ?_,h⟩
    have g := hw x
    simp only [h x] at g
    split_ifs at g <;> first | omega | tauto


lemma ed_kern {A B : U →+ EL F}
    (hs : ∀ u v, ed (A u) (A v) + ed (B u) (B v) = 0)
    {u v : U} (ha : ed (A u) (A v) ≠ 0) (x : U) (hx : B x = 0) : A x = 0 := by
  have h1 := hs x v
  have h2 := hs u x
  have hz (y : EL F) : ed 0 y = 0 ∧ ed y 0 = 0 := by simp [ed]
  rw [hx,(hz _).1,add_zero] at h1
  rw [hx,(hz _).2,add_zero] at h2
  simpa [h1,h2] using (ed_expand ha (A x)).symm

open Finset
variable {n p m : ℕ}

noncomputable def eOrth (p m : ℕ) (C : AddSubgroup (EW F n)) :=
  ∀ u v : C, (∑ j ∈ range m, (∑ i, ed (u.val i) (v.val i)) ^ (p ^ j)) = 0

noncomputable def eExtend {C D : AddSubgroup (EW F n)} (f : C ≃+ D) :=
  ∃ (π : Equiv.Perm (Fin n)) (a b c d : Fin n → F),
    (∀ i, a i*d i-b i*c i = 1) ∧ ∀ u : C, ∀ i, (f u).val i =
      eMat (a i) (b i) (c i) (d i) (u.val (π.symm i))

noncomputable def eQep (F : Type) [Field F] (p m n : ℕ) : Prop :=
  ∀ C D : AddSubgroup (EW F n), eOrth p m C → eOrth p m D →
    ∀ f : C ≃+ D, (∀ u : C, ew (f u).val = ew u.val) → eExtend f

noncomputable def eAt {C : AddSubgroup (EW F n)} (i : Fin n) : C →+ EL F where
  toFun u := u.val i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eOne (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a) : eQep F p 1 1 := by
  classical
  intro C D hC hD f hw
  let A : C →+ EL F := eAt 0
  let B : C →+ EL F := (eAt 0).comp f.toAddMonoidHom
  have hk : ek A B := by
    intro u
    have h := hw u
    simp only [ew_sum, Fin.sum_univ_one] at h
    change u.val 0 = 0 ↔ (f u).val 0 = 0
    split_ifs at h <;> first | omega | tauto
  have he (u v : C) : ed (A u) (A v) = ed (B u) (B v) := by
    have h1 := hC u v
    have h2 := hD (f u) (f v)
    simp only [sum_range_one, pow_zero, pow_one, Fin.sum_univ_one] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨a,b,c,d,hd,hm⟩ := fit_of_ed hp hk he
  refine ⟨1,fun _ => a,fun _ => b,fun _ => c,fun _ => d,fun _ => hd,fun u i => ?_⟩
  fin_cases i
  exact hm u

lemma ePrimeSpan [Fact (Nat.Prime p)] (x : GaloisField p 1) :
    ∃ k : ℕ, k < p ∧ (k : GaloisField p 1) = x := by
  classical
  let := Fintype.ofFinite (GaloisField p 1)
  let e := ZMod.ringEquivOfPrime (GaloisField p 1) (Fact.out : Nat.Prime p)
    (by rw [← Nat.card_eq_fintype_card,GaloisField.card p 1 (by decide),pow_one])
  obtain ⟨a,rfl⟩ := e.surjective x
  exact ⟨a.val,ZMod.val_lt a,by rw [← map_natCast e,ZMod.natCast_zmod_val]⟩

noncomputable def eEnc (A : U →+ EW F n) (hA : Function.Injective A) : U ≃+ A.range :=
  AddEquiv.ofBijective A.rangeRestrict
    ⟨fun _ _ h => hA (congrArg Subtype.val h),A.rangeRestrict_surjective⟩

noncomputable def eScaled (t : Fin n → F) : EL F →+ EW F n where
  toFun x i := (x.1,t i*x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

lemma eScaledInj (t : Fin n → F) (i : Fin n) (ht : t i ≠ 0) :
    Function.Injective (eScaled t) := by
  intro x y he
  have h := congrFun he i
  simp [eScaled,Prod.ext_iff,ht] at h
  exact Prod.ext h.1 h.2

lemma eScaledOrth (t : Fin n → F) (ht : ∑ i, t i = 0) (x y : EL F) :
    ∑ i, ed (eScaled t x i) (eScaled t y i) = 0 := by
  have he (i : Fin n) : ed (eScaled t x i) (eScaled t y i) = t i * ed x y := by
    simp [ed,eScaled]
    ring
  simp only [he,← Finset.sum_mul,ht,zero_mul]


abbrev Loc (F : Type) [Field F] := EL F ≃ₗ[F] EL F
def symp (t : Loc F) := ∀ x y, ed (t x) (t y) = ed x y
def move (π : Equiv.Perm (Fin n)) (t : Fin n → Loc F) (x : EW F n) (i : Fin n) :=
  t i (x (π.symm i))
def good (p m : ℕ) (C : AddSubgroup (EW F n)) :=
  eOrth p m C ∧ ∀ i, ∃ u : C, u.val i ≠ 0
def extendsTo {C D : AddSubgroup (EW F n)} (f : C ≃+ D) :=
  ∃ (π : Equiv.Perm (Fin n)) (t : Fin n → Loc F),
    (∀ i, symp (t i)) ∧ ∀ u : C, move π t u.val = (f u).val
def equivCodes (C D : AddSubgroup (EW F n)) :=
  ∃ (π : Equiv.Perm (Fin n)) (t : Fin n → Loc F),
    (∀ i, symp (t i)) ∧ Set.image (move π t) (C : Set (EW F n)) = (D : Set (EW F n))
def isoSet (F : Type) [Field F] (p m : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ C D : AddSubgroup (EW F n), good p m C ∧ good p m D ∧
    ∃ f : C ≃+ D, (∀ u, ew (f u).val = ew u.val) ∧ ¬ extendsTo f}
def pairSet (F : Type) [Field F] (p m : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ C D : AddSubgroup (EW F n), good p m C ∧ good p m D ∧
    (∃ f : C ≃+ D, ∀ u, ew (f u).val = ew u.val) ∧ ¬ equivCodes C D}
lemma takesRange {C D : AddSubgroup (EW F n)} {f : C ≃+ D}
    (h : extendsTo f) : equivCodes C D := by
  obtain ⟨π,t,ht,he⟩ := h
  refine ⟨π,t,ht,Set.ext fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    rw [he (⟨x,hx⟩ : C)]
    exact (f ⟨x,hx⟩).property
  · intro hy
    obtain ⟨u,hu⟩ := f.surjective ⟨y,hy⟩
    exact ⟨u.val,u.property,(he u).trans (congrArg Subtype.val hu)⟩

lemma pairIso : pairSet F p m ⊆ isoSet F p m := by
  rintro n ⟨hn,C,D,hC,hD,⟨f,hf⟩,h⟩
  exact ⟨hn,C,D,hC,hD,f,hf,fun e => h (takesRange e)⟩

noncomputable def sl (a b c d : F) (h : a*d-b*c = 1) : Loc F where
  toFun := eMat a b c d
  invFun := eMat d (-b) (-c) a
  map_add' x y := by ext <;> simp [eMat] <;> ring
  map_smul' r x := by ext <;> simp [eMat] <;> ring
  left_inv x := by
    apply Prod.ext
    · simp [eMat]; linear_combination x.1 * h
    · simp [eMat]; linear_combination x.2 * h
  right_inv x := by
    apply Prod.ext
    · simp [eMat]; linear_combination x.1 * h
    · simp [eMat]; linear_combination x.2 * h

lemma fromMat {C D : AddSubgroup (EW F n)} {f : C ≃+ D} (h : eExtend f) : extendsTo f := by
  obtain ⟨π,a,b,c,d,hd,he⟩ := h
  exact ⟨π,fun i => sl _ _ _ _ (hd i),fun i => ed_map _ _ _ _ (hd i),
    fun u => funext fun i => (he u i).symm⟩

lemma noOne [Fact (Nat.Prime p)] : 1 ∉ isoSet (GaloisField p 1) p 1 := by
  rintro ⟨_,C,D,hC,hD,f,hf,h⟩
  exact h (fromMat (eOne (fun x => (ePrimeSpan x).imp fun _ z => z.2) C D hC.1 hD.1 f hf))

lemma encPair (hn : 0 < n) (A B : U →+ EW F n) (hA : Function.Injective A)
    (hB : Function.Injective B) (hC : good p m A.range) (hD : good p m B.range)
    (hw : ∀ x, ew (B x) = ew (A x)) (hne : ¬ equivCodes A.range B.range) :
    n ∈ pairSet F p m := by
  let e := eEnc A hA
  let g := eEnc B hB
  refine ⟨hn,A.range,B.range,hC,hD,⟨e.symm.trans g,?_⟩,hne⟩
  intro u
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact hw x

lemma rangeImage {A B : U →+ EW F n} {π : Equiv.Perm (Fin n)} {t : Fin n → Loc F}
    (he : Set.image (move π t) (A.range : Set (EW F n)) = (B.range : Set (EW F n)))
    (x : U) : ∃ y, move π t (A x) = B y := by
  have hh : move π t (A x) ∈ (B.range : Set (EW F n)) := he ▸
    Set.mem_image_of_mem _ (show A x ∈ (A.range : Set (EW F n)) from ⟨x,rfl⟩)
  obtain ⟨y,hy⟩ := hh
  exact ⟨y,hy.symm⟩

open Finset

lemma wideBij (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hs : ∀ u v, ed (A u) (A v) + ed (B u) (B v) = 0)
    (hz : ∀ x, A x = 0 → B x = 0 → x = 0)
    {u v : U} (ha : ed (A u) (A v) ≠ 0) :
    Function.Bijective A ∧ ek A B := by
  have hb : ed (B u) (B v) ≠ 0 := by
    intro h
    exact ha (by simpa [h] using hs u v)
  have hk : ek A B := fun x => ⟨ed_kern (A := B) (B := A)
    (fun u v => by rw [add_comm]; exact hs u v) hb x,ed_kern hs ha x⟩
  refine ⟨⟨?_,?_⟩,hk⟩
  · intro x y h
    have e : A (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hz _ e ((hk _).mp e))
  · intro x
    obtain ⟨i,hi⟩ := hp (ed x (A v) / ed (A u) (A v))
    obtain ⟨j,hj⟩ := hp (ed (A u) x / ed (A u) (A v))
    refine ⟨i • u + j • v,?_⟩
    rw [map_add,map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul F,
      ← Nat.cast_smul_eq_nsmul F,hi,hj]
    exact ed_expand ha x

lemma noTwoAux (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B J K : U →+ EL F} (ha : ek A J) (hb : ek B K)
    (hs : ∀ u v, ed (A u) (A v) + ed (B u) (B v) = 0)
    (ht : ∀ u v, ed (J u) (J v) + ed (K u) (K v) = 0)
    (hz : ∀ x, A x = 0 → B x = 0 → x = 0) :
    ∃ g : U ≃+ U, fit A (J.comp g.toAddMonoidHom) ∧ fit B (K.comp g.toAddMonoidHom) := by
  by_cases he : ∀ u v, ed (A u) (A v) = 0
  · have hf (u v : U) : ed (B u) (B v) = 0 := by simpa [he] using hs u v
    exact ⟨AddEquiv.refl U, fit_of_ed hp ha (fun u v => (he u v).trans
      (ek_zero hp ha u v (he u v)).symm),fit_of_ed hp hb (fun u v => (hf u v).trans
      (ek_zero hp hb u v (hf u v)).symm)⟩
  push Not at he
  obtain ⟨u,v,hu⟩ := he
  have hj : ed (J u) (J v) ≠ 0 := fun h =>
    hu (ek_zero hp (A := J) (B := A) (fun x => (ha x).symm) u v h)
  obtain ⟨hA,hAB⟩ := wideBij hp hs hz hu
  obtain ⟨hJ,hJK⟩ := wideBij hp ht (fun x j k => hz x ((ha x).mpr j) ((hb x).mpr k)) hj
  let g := (AddEquiv.ofBijective A hA).trans (AddEquiv.ofBijective J hJ).symm
  have hg (x) : J (g x) = A x := (AddEquiv.ofBijective J hJ).apply_symm_apply (A x)
  refine ⟨g,fit_of_ed hp (fun x => ?_) (fun x y => ?_),
    fit_of_ed hp (fun x => ?_) (fun x y => ?_)⟩
  · change A x = 0 ↔ J (g x) = 0
    rw [hg]
  · change _ = ed (J (g x)) (J (g y))
    rw [hg,hg]
  · change B x = 0 ↔ K (g x) = 0
    rw [← hJK (g x),hg,hAB x]
  · change _ = ed (K (g x)) (K (g y))
    have h := ht (g x) (g y)
    rw [hg,hg] at h
    exact add_left_cancel ((hs x y).trans h.symm)

lemma noTwo [Fact (Nat.Prime p)] : 2 ∉ pairSet (GaloisField p 1) p 1 := by
  classical
  let F := GaloisField p 1
  have hp (x : F) : ∃ k : ℕ, (k:F) = x := (ePrimeSpan x).imp fun _ z => z.2
  rintro ⟨_,C,D,⟨hC,_⟩,⟨hD,_⟩,⟨f,hw⟩,hne⟩
  let A : C →+ EL F := eAt 0
  let B : C →+ EL F := eAt 1
  let J : C →+ EL F := (eAt 0).comp f.toAddMonoidHom
  let K : C →+ EL F := (eAt 1).comp f.toAddMonoidHom
  have he (u v : C) : ed (A u) (A v)+ed (B u) (B v) = 0 := by
    have ht := hC u v
    simp only [sum_range_one,pow_zero,pow_one,Fin.sum_univ_two] at ht
    exact ht
  have he' (u v : C) : ed (J u) (J v)+ed (K u) (K v) = 0 := by
    have ht := hD (f u) (f v)
    simp only [sum_range_one,pow_zero,pow_one,Fin.sum_univ_two] at ht
    exact ht
  have hz (x : C) (ha : A x = 0) (hb : B x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact ha
    · exact hb
  have hmatch := cross A B J K (fun x => by
    have hx := (hw x).symm
    simp only [ew_sum,Fin.sum_univ_two] at hx
    exact hx)
  apply hne
  rcases hmatch with ⟨h1,h2⟩|⟨h1,h2⟩
  · obtain ⟨g,⟨a,b,c,d,h3,h4⟩,⟨r,s,t,w,h5,h6⟩⟩ := noTwoAux hp h1 h2 he he' hz
    apply takesRange (f := g.trans f)
    apply fromMat
    refine ⟨1,![a,r],![b,s],![c,t],![d,w],?_,?_⟩
    · intro i; fin_cases i
      · exact h3
      · exact h5
    · intro u i; fin_cases i
      · exact h4 u
      · exact h6 u
  · obtain ⟨g,⟨a,b,c,d,h3,h4⟩,⟨r,s,t,w,h5,h6⟩⟩ := noTwoAux hp h2 h1
      (fun u v => by rw [add_comm]; exact he u v) he' (fun x h k => hz x k h)
    apply takesRange (f := g.trans f)
    apply fromMat
    refine ⟨Equiv.swap 0 1,![a,r],![b,s],![c,t],![d,w],?_,?_⟩
    · intro i; fin_cases i
      · exact h3
      · exact h5
    · intro u i; fin_cases i
      · simpa [J,B,eAt] using h4 u
      · simpa [K,A,eAt] using h6 u

open Finset

lemma scGood (p : ℕ) (s : Fin n → F) (hs : ∑ i, s i = 0) :
    good p 1 (eScaled s).range := by
  constructor
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    simp only [sum_range_one,pow_zero,pow_one,eScaledOrth s hs]
  intro i
  exact ⟨⟨_,(1,0),rfl⟩,by simp [eScaled,Prod.ext_iff]⟩

lemma scWeight (s t : Fin n → F) (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (x : EL F) : ew (eScaled t x) = ew (eScaled s x) := by
  classical
  rw [ew_sum,ew_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [eScaled,Prod.ext_iff,ht i,hs i]

lemma scIso (s t : Fin n → F) (j : Fin n)
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0) (h1 : ∑ i, s i = 0) (h2 : ∑ i, t i = 0)
    (hd : ∀ i, t j ≠ s i) : n ∈ isoSet F p 1 := by
  let e := eEnc _ (eScaledInj s j (hs j))
  let g := eEnc _ (eScaledInj t j (ht j))
  let f := e.symm.trans g
  have hf (x : EL F) : f (e x) = g x := by simp [f]
  refine ⟨Nat.zero_lt_of_lt j.isLt,_,_,scGood p s h1,scGood p t h2,f,?_,?_⟩
  · intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    rw [hf]
    exact scWeight s t hs ht x
  rintro ⟨π,u,h,he⟩
  have hq (x : EL F) : u j (eScaled s x (π.symm j)) = eScaled t x j := by
    have w := he (e x)
    rw [hf] at w
    exact congrFun w j
  apply hd (π.symm j)
  have z := h j (eScaled s (1,0) (π.symm j)) (eScaled s (0,1) (π.symm j))
  rw [hq,hq] at z
  simpa [ed,eScaled] using z

lemma largeIso [Fact (Nat.Prime p)] (hp : 3 < p) : 2 ∈ isoSet (GaloisField p 1) p 1 := by
  have h2 : (2 : GaloisField p 1) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField p 1) p 2).mp h
  have h3 : (3 : GaloisField p 1) ≠ 0 := by
    have h : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField p 1) p 3).mp h
  apply scIso ![1,-1] ![2,-2] 0
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp [h2]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i
    · change (2 : GaloisField p 1) ≠ 1
      intro h
      exact one_ne_zero (α := GaloisField p 1) (by linear_combination h)
    · change (2 : GaloisField p 1) ≠ -1
      intro h
      exact h3 (by linear_combination h)


lemma scPair (s t : Fin n → F) (i j : Fin n)
    (hs : ∀ k, s k ≠ 0) (ht : ∀ k, t k ≠ 0) (h1 : ∑ k, s k = 0) (h2 : ∑ k, t k = 0)
    (hij : i ≠ j) (heq : s i = s j) (hd : Function.Injective t) : n ∈ pairSet F p 1 := by
  apply encPair (Nat.zero_lt_of_lt i.isLt) _ _ (eScaledInj s i (hs i)) (eScaledInj t i (ht i))
    (scGood p s h1) (scGood p t h2) (scWeight s t hs ht)
  rintro ⟨π,u,hu,he⟩
  obtain ⟨x,hx⟩ := rangeImage he (1,0)
  obtain ⟨y,hy⟩ := rangeImage he (0,1)
  have h (k) : t (π k) * ed x y = s k := by
    have h' : ed (move π u (eScaled s (1,0)) (π k))
        (move π u (eScaled s (0,1)) (π k)) =
        ed (eScaled s (1,0) (π.symm (π k))) (eScaled s (0,1) (π.symm (π k))) := hu _ _ _
    rw [hx,hy,Equiv.symm_apply_apply] at h'
    simp [eScaled,ed] at h' ⊢
    rw [← h']
    ring
  have hn : ed x y ≠ 0 := fun hz => hs i (by rw [← h,hz,mul_zero])
  exact hij (π.injective (hd (mul_right_cancel₀ hn ((h i).trans (heq.trans (h j).symm)))))

lemma largePair [Fact (Nat.Prime p)] (hp : 5 < p) : 3 ∈ pairSet (GaloisField p 1) p 1 := by
  have hn (k : ℕ) (hk : 0 < k) (hl : k ≤ 5) : (k : GaloisField p 1) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (GaloisField p 1) p k).mp (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have h2 := hn 2 (by decide) (by decide)
  have h3 := hn 3 (by decide) (by decide)
  have h4 := hn 4 (by decide) (by decide)
  have h5 := hn 5 (by decide) (by decide)
  norm_num at h2 h3 h4 h5
  have h12 : (1 : GaloisField p 1) ≠ 2 := fun h =>
    one_ne_zero (α := GaloisField p 1) (by linear_combination -h)
  have h13 : (1 : GaloisField p 1) ≠ -3 := fun h => h4 (by linear_combination h)
  have h23 : (2 : GaloisField p 1) ≠ -3 := fun h => h5 (by linear_combination h)
  apply scPair ![1,1,-2] ![1,2,-3] 0 1
  · intro i; fin_cases i <;> simp [h2]
  · intro i; fin_cases i <;> simp [h2,h3]
  · simp [Fin.sum_univ_succ]; ring
  · simp [Fin.sum_univ_succ]; ring
  · decide
  · rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h12,h12.symm,h13,h13.symm,h23,h23.symm]

open Finset
lemma diffTrace [Fact (Nat.Prime p)] (hm : 1 < m) (x : GaloisField p m) :
    ∑ j ∈ range m, (x^p-x)^(p^j) = 0 := by
  let K := GaloisField p m
  let := Fintype.ofFinite K
  have hc : Fintype.card K = p^m := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by omega)]
  have h (j : ℕ) : (x^p-x)^(p^j) = x^(p^(j+1))-x^(p^j) := by
    rw [sub_pow_char_pow,← pow_mul,pow_succ' p j]
  simp_rw [h]
  rw [sum_range_sub (fun j => x^(p^j)),pow_zero,pow_one,← hc,FiniteField.pow_card,sub_self]

lemma higherPair [Fact (Nat.Prime p)] (hm : 1 < m) : 1 ∈ pairSet (GaloisField p m) p m := by
  classical
  let L := GaloisField p m
  let σ := FiniteField.frobeniusAlgHom (ZMod p) L
  let r := algebraMap (ZMod p) L
  have hσ : σ ≠ 1 := by
    intro h
    have ho : orderOf σ = m :=
      (FiniteField.orderOf_frobeniusAlgHom (ZMod p) L).trans (GaloisField.finrank p (by omega))
    rw [h,orderOf_one] at ho
    omega
  obtain ⟨u,hu⟩ : ∃ u, σ u ≠ u := by
    by_contra! h
    apply hσ
    ext x
    exact h x
  let c := σ u - u
  have hc : c ≠ 0 := sub_ne_zero.mpr hu
  have hr (a : ZMod p) : σ (r a) = r a := σ.commutes a
  let A : EL (ZMod p) →+ EW L 1 := {
    toFun := fun x _ => (r x.1 + u*r x.2,0)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp [mul_add]; ring }
  let B : EL (ZMod p) →+ EW L 1 := {
    toFun := fun x _ => (r x.1,c*r x.2)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp [mul_add] }
  have hA : Function.Injective A := by
    intro x y h
    have e : r x.1 + u*r x.2 = r y.1 + u*r y.2 := congrArg Prod.fst (congrFun h 0)
    have e' := congrArg σ e
    rw [map_add,map_add,map_mul,map_mul,hr,hr,hr,hr] at e'
    have h2 : r x.2 = r y.2 := by
      apply mul_left_cancel₀ hc
      unfold c
      linear_combination e' - e
    rw [h2] at e
    exact Prod.ext (r.injective (add_right_cancel e)) (r.injective h2)
  have hB : Function.Injective B := by
    intro x y h
    have e := congrFun h 0
    exact Prod.ext (r.injective (congrArg Prod.fst e))
      (r.injective (mul_left_cancel₀ hc (congrArg Prod.snd e)))
  apply encPair (by decide) A B hA hB
  · constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      apply sum_eq_zero
      intro j _
      simp only [Fin.sum_univ_one,A,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ed,mul_zero,sub_self]
      exact zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
    · intro i
      exact ⟨⟨_,(1,0),rfl⟩,by simp [A,Prod.ext_iff]⟩
  · constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      let z := u * r (ed x y)
      have e : ed (B x 0) (B y 0) = z^p-z := by
        have hz : z^p = σ z := by simp [σ,FiniteField.frobeniusAlgHom_apply]
        rw [hz,show σ z = σ u * r (ed x y) by rw [show z = u*r (ed x y) from rfl,map_mul,hr]]
        simp [B,c,z,ed]
        ring
      simp only [Fin.sum_univ_one,e]
      exact diffTrace hm z
    · intro i
      exact ⟨⟨_,(1,0),rfl⟩,by simp [B,Prod.ext_iff]⟩
  · intro x
    have h (M : EL (ZMod p) →+ EW L 1) (hM : Function.Injective M) :
        M x 0 = 0 ↔ x = 0 := by
      constructor
      · intro hx
        apply hM
        rw [map_zero]
        funext j
        fin_cases j
        exact hx
      · rintro rfl
        simp
    simp only [ew_sum,Fin.sum_univ_one,h A hA,h B hB]
  rintro ⟨π,t,ht,he⟩
  have pull (x : EL (ZMod p)) : ∃ y, move π t (A y) = B x := by
    have h : B x ∈ Set.image (move π t) (A.range : Set (EW L 1)) := by
      rw [he]
      exact ⟨x,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := h
    exact ⟨y,hy⟩
  obtain ⟨x,hx⟩ := pull (1,0)
  obtain ⟨y,hy⟩ := pull (0,1)
  have he' : ed (move π t (A x) 0) (move π t (A y) 0) =
      ed (A x (π.symm 0)) (A y (π.symm 0)) := ht _ _ _
  rw [hx,hy] at he'
  exact hc (by simpa [ed,A,B] using he')

open Finset

abbrev IndexC (F : Type) := Unit ⊕ (Option F × Bool)
abbrev Msg (F : Type) := F × F × F

noncomputable def swC (b : Bool) (v : Msg F) : Msg F :=
  if b then (v.2.1,v.1,v.2.2) else v
noncomputable def colC (x y z : F) (a : Option F) (b : Bool) : EL F :=
  match a with
  | none => (x,0)
  | some k => (y, if b then z+k*x else -(z+k*x))

noncomputable def rawC (s : Bool) (v : Msg F) : IndexC F → EL F
  | .inl _ => (v.1,0)
  | .inr (a,b) => colC (swC s v).1 (swC s v).2.1 (swC s v).2.2 a b

noncomputable def packC (e : Fin n ≃ IndexC F) (s : Bool) : Msg F →+ EW F n where
  toFun v i := rawC s v (e i)
  map_zero' := by
    funext i
    change rawC s 0 (e i) = 0
    rcases e i with u|⟨a,b⟩
    · rfl
    cases a <;> cases s <;> simp [rawC,colC,swC,Prod.ext_iff]
  map_add' u v := by
    funext i
    change rawC s (u+v) (e i) = rawC s u (e i) + rawC s v (e i)
    rcases e i with w|⟨a,b⟩
    · simp [rawC]
    cases a <;> cases s <;> cases b <;> simp [rawC,colC,swC,Prod.ext_iff] <;> ring

lemma packInj (e : Fin n ≃ IndexC F) (s : Bool) : Function.Injective (packC e s) := by
  intro u v h
  have h' (j : IndexC F) : rawC s u j = rawC s v j := by
    simpa [packC] using congrFun h (e.symm j)
  have hx := h' (.inr (none,true))
  have hy := h' (.inr (some 0,true))
  cases s <;> simp [rawC,colC,swC,Prod.ext_iff] at hx hy <;> simp [Prod.ext_iff,hx,hy.1,hy.2]

lemma packGood [Fintype F] (p : ℕ) (e : Fin n ≃ IndexC F) (s : Bool) : good p 1 (packC e s).range := by
  constructor
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    simp only [sum_range_one,pow_zero,pow_one]
    rw [Fintype.sum_equiv e (fun i => ed (packC e s x i) (packC e s y i)) (fun j => ed (rawC s x j) (rawC s y j)) (fun _ => rfl),
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    have he (a : Option F) :
        (∑ b : Bool, ed (rawC s x (.inr (a,b))) (rawC s y (.inr (a,b)))) = 0 := by
      cases a <;> simp [rawC,colC,ed]; ring
    simp only [he,sum_const_zero,add_zero,Fintype.sum_unique]
    simp [rawC,ed]
  · intro i
    refine ⟨⟨_,(1,1,0),rfl⟩,?_⟩
    change rawC s (1,1,0) (e i) ≠ 0
    rcases e i with u|⟨a,b⟩
    · simp [rawC,Prod.ext_iff]
    cases a <;> cases s <;> simp [rawC,colC,swC,Prod.ext_iff]

open Classical in
noncomputable def flagC (v : EL F) : ℕ := if v = 0 then 0 else 1

noncomputable def blockC [Fintype F] (x y z : F) : ℕ :=
  ∑ a : Option F, ∑ b : Bool, flagC (colC x y z a b)

lemma blockSpecial [Fintype F] (x z : F) (hx : x ≠ 0) :
    blockC x 0 z = blockC 0 x z := by
  classical
  have eq (k : F) : z + k*x = 0 ↔ k = -z/x := by
    rw [eq_div_iff hx]
    constructor <;> intro h <;> linear_combination h
  have h (k : F) :
      (∑ b : Bool, flagC (colC x 0 z (.some k) b)) + (if k = -z/x then 2 else 0) = 2 := by
    by_cases hk : k = -z/x <;>
      simp [colC,flagC,Prod.ext_iff,eq,hk,-neg_add_rev]
  have hh := Finset.sum_congr (s₁ := univ) rfl fun k _ => h k
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at hh
  rw [blockC,blockC,Fintype.sum_option,Fintype.sum_option]
  have hn : (∑ b : Bool, flagC (colC x 0 z none b)) = 2 := by
    simp [colC,flagC,Prod.ext_iff,hx]
  have hn' : (∑ b : Bool, flagC (colC 0 x z none b)) = 0 := by
    simp [colC,flagC,Prod.ext_iff]
  have hk (k : F) : (∑ b : Bool, flagC (colC 0 x z (.some k) b)) = 2 := by
    simp [colC,flagC,Prod.ext_iff,hx]
  simp only [hn,hn',hk,zero_add]
  omega

lemma blockSwap [Fintype F] (x y z : F) : blockC x y z = blockC y x z := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · rw [hy]
    exact (blockSpecial y z hy).symm
  by_cases hy : y = 0
  · rw [hy]; exact blockSpecial x z hx
  unfold blockC
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  cases a <;> simp [colC,flagC,hx,hy,Prod.ext_iff]

lemma packWeight [Fintype F] (e : Fin n ≃ IndexC F) (v : Msg F) :
    ew (packC e true v) = ew (packC e false v) := by
  classical
  have h (s : Bool) : ew (packC e s v) =
      flagC (v.1,0) + blockC (swC s v).1 (swC s v).2.1 (swC s v).2.2 := by
    rw [ew_sum]
    change (∑ i, flagC (rawC s v (e i))) = _
    rw [Fintype.sum_equiv e _ (fun j => flagC (rawC s v j)) (fun _ => rfl),
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rfl
  rw [h,h]
  exact congrArg (flagC (v.1,0) + ·) (blockSwap v.2.1 v.1 v.2.2)

lemma rankLine (j : IndexC F) (h : ∀ u v : Msg F,
    ed (rawC false u j) (rawC false v j) = 0) (x : Msg F) :
    rawC false x j = 0 ↔ x.1 = 0 := by
  rcases j with w|⟨a,b⟩
  · simp [rawC,Prod.ext_iff]
  cases a with
  | none => simp [rawC,colC,swC,Prod.ext_iff]
  | some k =>
    have e := h (0,1,0) (0,0,1)
    cases b <;> simp [rawC,colC,swC,ed] at e

lemma packIneq (e : Fin n ≃ IndexC F) :
    ¬ equivCodes (packC e false).range (packC e true).range := by
  rintro ⟨π,t,ht,he⟩
  have h (i : Fin n) (hi : ∀ v : Msg F, (packC e true v i).2 = 0) (x : Msg F) :
      move π t (packC e false x) i = 0 ↔ x.1 = 0 := by
    rw [move,← map_zero (t i), (t i).injective.eq_iff]
    apply rankLine (e (π.symm i))
    intro u v
    obtain ⟨u',hu⟩ := rangeImage he u
    obtain ⟨v',hv⟩ := rangeImage he v
    have hh : ed (move π t (packC e false u) i) (move π t (packC e false v) i) =
        ed (rawC false u (e (π.symm i))) (rawC false v (e (π.symm i))) := ht i _ _
    rw [← hh,hu,hv,ed,hi,hi,mul_zero,mul_zero,sub_self]
  have hh : packC e true (0,1,0) ∈ Set.image (move π t) ((packC e false).range : Set (EW F n)) := by
    rw [he]
    exact ⟨_,rfl⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hh
  have h0 := h (e.symm (.inl ())) (by simp [packC,rawC]) x
  have h1 := h (e.symm (.inr (none,true))) (by simp [packC,rawC,colC]) x
  rw [hx] at h0 h1
  simp [packC,rawC,swC,colC,Prod.ext_iff] at h0 h1
  exact h1 h0

lemma allPair [Fintype F] (p : ℕ) : 2*Fintype.card F+3 ∈ pairSet F p 1 := by
  let e : Fin (2*Fintype.card F+3) ≃ IndexC F :=
    Fintype.equivOfCardEq (by simp [IndexC]; omega)
  exact encPair (by omega) _ _ (packInj e false) (packInj e true)
    (packGood p e false) (packGood p e true) (packWeight e) (packIneq e)

lemma primePair (p : ℕ) [Fact (Nat.Prime p)] :
    2*p+3 ∈ pairSet (GaloisField p 1) p 1 := by
  let := Fintype.ofFinite (GaloisField p 1)
  simpa only [← Nat.card_eq_fintype_card,GaloisField.card p 1 (by decide),pow_one] using
    allPair (F := GaloisField p 1) p


lemma primPrime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun x y : ℕ => ¬ y % x = 0 ∨ x = 1) :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not.or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1)))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero,id_eq,imp_iff_not_or]

-- For each of 2, 3 and 5 scan lengths through 2*p+3. At each length the
-- tests use only subsets of the finite word space and maps between finite
-- sets. Check the group, support, trace and weight conditions pointwise,
-- then test all permutations and all symplectic coordinate maps.
-- These three fixed table entries suffice for the computability argument.
-- Enumerate the two witness tests separately, over the indicated finite interval.
open Classical in
noncomputable def firstC (S : Set ℕ) (b : ℕ) :=
  let T := (Finset.range (b+1)).filter (fun k => k ∈ S)
  if h : T.Nonempty then T.min' h else b

lemma firstLeast {S : Set ℕ} {b : ℕ} (hb : b ∈ S) : IsLeast S (firstC S b) := by
  classical
  let T := (Finset.range (b+1)).filter (fun k => k ∈ S)
  have h (k : ℕ) : k ∈ T ↔ k ≤ b ∧ k ∈ S := by simp [T]
  have ht : T.Nonempty := ⟨b,(h b).mpr ⟨le_rfl,hb⟩⟩
  have he : firstC S b = T.min' ht := by
    change (if h : T.Nonempty then T.min' h else b) = _
    rw [dite_eq_left ht]
  rw [he]
  have hk := (h _).mp (T.min'_mem ht)
  refine ⟨hk.2,fun k hS => ?_⟩
  rcases le_total k b with hkb|hbk
  · exact T.min'_le _ ((h _).mpr ⟨hkb,hS⟩)
  exact hk.1.trans hbk

noncomputable def tabC (p : ℕ) [Fact (Nat.Prime p)] : ℕ × ℕ :=
  (firstC (isoSet (GaloisField p 1) p 1) (2*p+3),
    firstC (pairSet (GaloisField p 1) p 1) (2*p+3))

noncomputable def lengthsC (q : ℕ) : ℕ × ℕ :=
  if q.Prime then
    if q = 2 then tabC 2 else if q = 3 then tabC 3 else if q = 5 then @tabC 5 ⟨by decide⟩ else (2,3)
  else (1,1)

lemma computableC : Computable lengthsC := by
  apply Primrec.to_comp
  exact Primrec.ite primPrime
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5))
          (Primrec.const _) (Primrec.const _)))) (Primrec.const _)

lemma largeMinC (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 < p) :
    IsLeast (isoSet (GaloisField p 1) p 1) 2 ∧ IsLeast (pairSet (GaloisField p 1) p 1) 3 := by
  refine ⟨⟨largeIso (by omega),?_⟩,⟨largePair hp,?_⟩⟩
  · intro k hk
    have h0 : 0 < k := hk.1
    have h1 : k ≠ 1 := fun e => noOne (p := p) (e ▸ hk)
    omega
  · intro k hk
    have h0 : 0 < k := hk.1
    have h1 : k ≠ 1 := fun e => noOne (p := p) (pairIso (e ▸ hk))
    have h2 : k ≠ 2 := fun e => noTwo (p := p) (e ▸ hk)
    omega

lemma specC (p m : ℕ) [hp : Fact (Nat.Prime p)] (hm : 0 < m) :
    IsLeast (isoSet (GaloisField p m) p m) (lengthsC (p^m)).1 ∧
    IsLeast (pairSet (GaloisField p m) p m) (lengthsC (p^m)).2 := by
  rcases eq_or_lt_of_le (show 1 ≤ m from hm) with e|h
  · subst m
    rw [pow_one,lengthsC,ite_eq_left hp.out]
    have hs : IsLeast (isoSet (GaloisField p 1) p 1) (tabC p).1 ∧
        IsLeast (pairSet (GaloisField p 1) p 1) (tabC p).2 :=
      ⟨firstLeast (pairIso (primePair p)),firstLeast (primePair p)⟩
    split_ifs with h2 h3 h5
    · subst p; exact hs
    · subst p; exact hs
    · subst p; exact hs
    · apply largeMinC
      by_contra! h
      have hp' := hp.out
      interval_cases p <;> contradiction
  · rw [lengthsC,ite_eq_right (Nat.Prime.not_prime_pow h)]
    exact ⟨⟨pairIso (higherPair h),fun _ hk => hk.1⟩,⟨higherPair h,fun _ hk => hk.1⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨lengthsC,computableC,?_⟩
  intro p m hp hm
  let : Fact (Nat.Prime p) := ⟨hp⟩
  exact specC p m hm

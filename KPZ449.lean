import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Semicontinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to the stated uniqueness in MQR Remark 4.12

The construction is deterministic. The probability laws below are Dirac laws.
-/

open Set Filter MeasureTheory Asymptotics
open scoped Topology ENNReal

namespace KPZ449

abbrev Height := WithBot ℝ

structure UC where
  val : ℝ → Height
  usc : UpperSemicontinuous val
  linearUpper : ∃ A B : ℝ, 0 ≤ B ∧ ∀ x, val x ≤ ((A + B * |x| : ℝ) : Height)
  finiteSomewhere : ∃ x r : ℝ, val x = (r : Height)

instance : CoeFun UC (fun _ => ℝ → Height) := ⟨UC.val⟩

@[ext] lemma UC.ext {f g : UC} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def scores (f : UC) (k x : ℝ) : Set ℝ :=
  { a | ∃ y v : ℝ, f y = (v : Height) ∧ a = v - k * (x - y)^2 }

lemma scores_nonempty (f : UC) (k x : ℝ) : (scores f k x).Nonempty := by
  obtain ⟨y, v, hv⟩ := f.finiteSomewhere
  exact ⟨_, y, v, hv, rfl⟩

lemma score_upper {f : UC} {A B k x y v : ℝ} (hB : 0 ≤ B) (hk : 0 < k)
    (hAB : ∀ z, f z ≤ ((A + B * |z| : ℝ) : Height))
    (hy : f y = (v : Height)) :
    v - k * (x - y)^2 ≤ A + B * |x| + (B / 2)^2 / k := by
  have hv : v ≤ A + B * |y| := by
    have h := hAB y
    rwa [hy, WithBot.coe_le_coe] at h
  have htri : |y| ≤ |x| + |x - y| := by
    calc
      |y| = |x + (y - x)| := by congr 1; ring
      _ ≤ |x| + |y - x| := abs_add_le _ _
      _ = |x| + |x - y| := by rw [abs_sub_comm y x]
  have hprod := mul_le_mul_of_nonneg_left htri hB
  have he : k * (B / (2*k)) * 2 = B := by field_simp; ring
  have he2 : k * (B / (2*k))^2 = (B/2)^2/k := by
    field_simp; ring
  have hs := mul_nonneg hk.le (sq_nonneg (|x-y| - B/(2*k)))
  have hexpand : k * (|x-y| - B/(2*k))^2 =
      k * |x-y|^2 - (k * (B/(2*k)) * 2) * |x-y| + k * (B/(2*k))^2 := by ring
  rw [hexpand, he, he2] at hs
  rw [← sq_abs (x-y)]
  nlinarith only [hprod, hv, hs]

lemma scores_bdd (f : UC) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    BddAbove (scores f k x) := by
  obtain ⟨A, B, hB, hAB⟩ := f.linearUpper
  refine ⟨A + B * |x| + (B / 2)^2/k, ?_⟩
  rintro a ⟨y, v, hv, rfl⟩
  exact score_upper hB hk hAB hv

noncomputable def envelope (f : UC) (k x : ℝ) : ℝ := sSup (scores f k x)

lemma envelope_le_iff (f : UC) {k : ℝ} (hk : 0 < k) (x a : ℝ) :
    envelope f k x ≤ a ↔ ∀ y v : ℝ, f y = (v : Height) → v - k * (x-y)^2 ≤ a := by
  rw [envelope, csSup_le_iff (scores_bdd f hk x) (scores_nonempty f k x)]
  constructor
  · intro h y v hv
    exact h _ ⟨y, v, hv, rfl⟩
  · rintro h _ ⟨y, v, hv, rfl⟩
    exact h y v hv

lemma score_le_envelope (f : UC) {k : ℝ} (hk : 0 < k) (x y v : ℝ)
    (hv : f y = (v : Height)) : v - k * (x - y)^2 ≤ envelope f k x :=
  (envelope_le_iff f hk x _).mp le_rfl y v hv

lemma envelope_convex (f : UC) {k : ℝ} (hk : 0 < k) :
    ConvexOn ℝ univ (fun x => envelope f k x + k*x^2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_sub_iff_add_le.mp
  apply (envelope_le_iff f hk _ _).mpr
  intro z v hv
  have hx := mul_le_mul_of_nonneg_left (score_le_envelope f hk x z v hv) ha
  have hy := mul_le_mul_of_nonneg_left (score_le_envelope f hk y z v hv) hb
  have hlin : (v - k*(a*x+b*y-z)^2) + k*(a*x+b*y)^2 =
      a*(v-k*(x-z)^2+k*x^2) + b*(v-k*(y-z)^2+k*y^2) := by
    linear_combination (k*z^2-v) * hab
  linarith only [hlin, hx, hy]

lemma envelope_continuous (f : UC) {k : ℝ} (hk : 0 < k) :
    Continuous (envelope f k) := by
  have h : Continuous (fun x => envelope f k x + k*x^2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((envelope_convex f hk).continuousOn isOpen_univ).continuousAt univ_mem
  have hp : Continuous (fun x : ℝ => k*x^2) := continuous_const.mul (continuous_id.pow 2)
  simpa only [add_sub_cancel_right] using h.sub hp

noncomputable def slice (f : UC) (k : ℝ) (hk : 0 < k) : UC where
  val x := (envelope f k x : Height)
  usc := by
    intro x a h
    cases a with
    | none => exact (not_lt_of_ge bot_le h).elim
    | some a =>
      have h' : envelope f k x < a := WithBot.coe_lt_coe.mp h
      filter_upwards [(envelope_continuous f hk).continuousAt.eventually_lt
        continuousAt_const h'] with y hy
      exact WithBot.coe_lt_coe.mpr hy
  linearUpper := by
    obtain ⟨A, B, hB, hAB⟩ := f.linearUpper
    refine ⟨A + (B/2)^2/k, B, hB, fun x => WithBot.coe_le_coe.mpr ?_⟩
    rw [add_right_comm]
    exact (envelope_le_iff f hk x _).mpr (fun y v hv => score_upper hB hk hAB hv)
  finiteSomewhere := ⟨0, envelope f k 0, rfl⟩

@[simp] lemma slice_apply (f : UC) (k : ℝ) (hk : 0 < k) (x : ℝ) :
    slice f k hk x = (envelope f k x : Height) := rfl

def scaleHeight (a : ℝ) (r : Height) : Height := r.map (fun v => a * v)

@[simp] lemma scaleHeight_bot (a : ℝ) :
    scaleHeight a (⊥ : Height) = ⊥ := rfl

@[simp] lemma scaleHeight_coe (a v : ℝ) :
    scaleHeight a (v : Height) = ((a*v : ℝ) : Height) := rfl

lemma scaleHeight_lt {a : ℝ} (ha : 0 < a) (r : Height) (v : ℝ) :
    scaleHeight a r < (v : Height) ↔ r < ((v/a : ℝ) : Height) := by
  induction r using WithBot.recBotCoe
  · simp
  · simp only [scaleHeight_coe, WithBot.coe_lt_coe]
    rw [lt_div_iff₀ ha, mul_comm]

def affineInput (f : UC) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) : UC where
  val x := scaleHeight a (f (b*x+c))
  usc := by
    intro x v hv
    induction v using WithBot.recBotCoe
    · exact (not_lt_of_ge bot_le hv).elim
    · have h := f.usc (b*x+c) _ ((scaleHeight_lt ha _ _).mp hv)
      have hc : Continuous (fun z : ℝ => b*z+c) :=
        (continuous_const.mul continuous_id).add continuous_const
      have he := hc.continuousAt.eventually h
      exact he.mono (fun _ h' => (scaleHeight_lt ha _ _).mpr h')
  linearUpper := by
    obtain ⟨A, B, hB, h⟩ := f.linearUpper
    refine ⟨a*(A+B*|c|), a*B*b, by positivity, ?_⟩
    intro x
    have ht : |b*x+c| ≤ b*|x|+|c| := by
      simpa [abs_mul, abs_of_pos hb] using abs_add_le (b*x) c
    have hh := h (b*x+c)
    generalize hfx : f (b*x+c) = r at hh ⊢
    induction r using WithBot.recBotCoe
    · exact bot_le
    · simp only [scaleHeight_coe, WithBot.coe_le_coe] at hh ⊢
      have hp := mul_le_mul_of_nonneg_left ht hB
      have h' := mul_le_mul_of_nonneg_left (hh.trans (add_le_add_left hp A)) ha.le
      nlinarith only [h']
  finiteSomewhere := by
    obtain ⟨y, v, hy⟩ := f.finiteSomewhere
    refine ⟨(y-c)/b, a*v, ?_⟩
    have h : b*((y-c)/b)+c = y := by field_simp
    change scaleHeight a (f (b*((y-c)/b)+c)) = _
    rw [h, hy, scaleHeight_coe]

noncomputable def dilate (α : ℝ) (ha : 0 < α) (f : UC) : UC :=
  affineInput f α⁻¹ (α^2) 0 (by positivity) (by positivity)

def translate (u : ℝ) (f : UC) : UC :=
  affineInput f 1 1 (-u) one_pos one_pos

@[simp] lemma scaleHeight_one (r : Height) : scaleHeight 1 r = r := by
  induction r using WithBot.recBotCoe <;> simp

@[simp] lemma translate_apply (u x : ℝ) (f : UC) : translate u f x = f (x-u) := by
  change scaleHeight 1 (f (1*x+(-u))) = _
  simp [sub_eq_add_neg]

lemma dilate_apply (α : ℝ) (ha : 0 < α) (f : UC) (x : ℝ) :
    dilate α ha f x = scaleHeight α⁻¹ (f (α^2*x)) := by
  change scaleHeight α⁻¹ (f (α^2*x+0)) = _
  rw [add_zero]

abbrev Evolution := ℝ → UC → UC

noncomputable def flow (c : ℝ) (hc : 0 < c) : Evolution :=
  fun t f => if ht : 0 < t then slice f (c/t) (div_pos hc ht) else f

@[simp] lemma flow_zero (c : ℝ) (hc : 0 < c) (f : UC) : flow c hc 0 f = f := by
  simp [flow]

lemma flow_apply_pos (c : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 < t) (f : UC) (x : ℝ) :
    flow c hc t f x = (envelope f (c/t) x : Height) := by
  simp [flow, ht]

lemma envelope_translate (f : UC) {k : ℝ} (hk : 0 < k) (x u : ℝ) :
    envelope (translate u f) k (x+u) = envelope f k x := by
  apply le_antisymm
  · apply (envelope_le_iff _ hk _ _).mpr
    intro y v hy
    rw [translate_apply] at hy
    convert score_le_envelope f hk x (y-u) v hy using 1; ring
  · apply (envelope_le_iff _ hk _ _).mpr
    intro y v hy
    have hh : translate u f (y+u) = (v : Height) := by simpa using hy
    convert score_le_envelope (translate u f) hk (x+u) (y+u) v hh using 1; ring

lemma flow_translate (c : ℝ) (hc : 0 < c) (t x u : ℝ) (f : UC) :
    flow c hc t (translate u f) (x+u) = flow c hc t f x := by
  by_cases ht : 0 < t
  · rw [flow_apply_pos c hc ht, flow_apply_pos c hc ht, envelope_translate f (div_pos hc ht)]
  · simp [flow, ht]

lemma scaleHeight_inv (a : ℝ) (ha : a ≠ 0) (r : Height) :
    scaleHeight a (scaleHeight a⁻¹ r) = r := by
  induction r using WithBot.recBotCoe
  · rfl
  · rw [scaleHeight_coe, scaleHeight_coe, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

lemma rescale_cost {α t : ℝ} (ha : α ≠ 0) (ht : t ≠ 0) (c x y : ℝ) :
    α * (c / (t / α^3) * (x / α^2 - y / α^2)^2) = c/t * (x-y)^2 := by
  field_simp; ring

lemma envelope_scale (c : ℝ) (hc : 0 < c) {α t : ℝ} (ha : 0 < α) (ht : 0 < t)
    (f : UC) (x : ℝ) :
    α * envelope (dilate α ha f) (c/(t/α^3)) (x/α^2) = envelope f (c/t) x := by
  have hk : 0 < c/(t/α^3) := by positivity
  have hk' : 0 < c/t := div_pos hc ht
  apply le_antisymm
  · rw [mul_comm α]
    apply (le_div_iff₀ ha).mp
    apply (envelope_le_iff _ hk _ _).mpr
    intro y v hy
    have hy' : f (α^2*y) = ((α*v : ℝ) : Height) := by
      have e := congrArg (scaleHeight α) hy
      rwa [dilate_apply, scaleHeight_inv α ha.ne', scaleHeight_coe] at e
    have he := score_le_envelope f hk' x (α^2*y) (α*v) hy'
    apply (le_div_iff₀ ha).mpr
    have hyadj : α^2*y/α^2 = y := by field_simp
    have hcost := rescale_cost ha.ne' ht.ne' c x (α^2*y)
    rw [hyadj] at hcost
    rw [mul_comm _ α, mul_sub, hcost]
    exact he
  · apply (envelope_le_iff _ hk' _ _).mpr
    intro y v hy
    have hyadj : α^2*(y/α^2) = y := by field_simp
    have hy' : dilate α ha f (y/α^2) = ((α⁻¹*v : ℝ) : Height) := by
      rw [dilate_apply, hyadj, hy, scaleHeight_coe]
    have he := mul_le_mul_of_nonneg_left
      (score_le_envelope (dilate α ha f) hk (x/α^2) (y/α^2) (α⁻¹*v) hy') ha.le
    have hcost := rescale_cost ha.ne' ht.ne' c x y
    have ha' : α*(α⁻¹*v) = v := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rwa [mul_sub, ha', hcost] at he

lemma flow_scale (c : ℝ) (hc : 0 < c) (α : ℝ) (ha : 0 < α) (t x : ℝ) (f : UC) :
    scaleHeight α (flow c hc (t/α^3) (dilate α ha f) (x/α^2)) = flow c hc t f x := by
  by_cases ht : 0 < t
  · have ht' : 0 < t / α^3 := by positivity
    rw [flow_apply_pos c hc ht', flow_apply_pos c hc ht, scaleHeight_coe]
    exact congrArg (fun v : ℝ => (v : Height)) (envelope_scale c hc ha ht f x)
  · have ht' : ¬ 0 < t / α^3 := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) (by positivity))
    have hx : α^2*(x/α^2) = x := by field_simp
    simp [flow, ht, ht', dilate_apply, hx, scaleHeight_inv α ha.ne']

def belowNeg (r s : Height) : Prop :=
  ∀ a : ℝ, s = (a : Height) → r ≤ ((-a : ℝ) : Height)

def Barrier (f : UC) : Set (ℝ → Height) := {p | ∀ x, belowNeg (p x) (f x)}

lemma slice_skew_iff (f g : UC) {k : ℝ} (hk : 0 < k) :
    (∀ x, belowNeg (slice g k hk x) (f x)) ↔
      ∀ x, belowNeg (slice f k hk x) (g x) := by
  have implication : ∀ F G : UC, (∀ x, belowNeg (slice G k hk x) (F x)) →
      ∀ x, belowNeg (slice F k hk x) (G x) := by
    intro F G h y b hb
    apply WithBot.coe_le_coe.mpr
    apply (envelope_le_iff _ hk _ _).mpr
    intro x a ha
    have le := (envelope_le_iff G hk x (-a)).mp (WithBot.coe_le_coe.mp (h x a ha)) y b hb
    rw [show (y-x)^2 = (x-y)^2 by ring]
    linarith only [le]
  exact ⟨implication f g, implication g f⟩

lemma flow_skew_iff (c : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 < t) (f g : UC) :
    (∀ x, belowNeg (flow c hc t g x) (f x)) ↔
      ∀ x, belowNeg (flow c hc t f x) (g x) := by
  simpa [flow, ht] using slice_skew_iff f g (div_pos hc ht)

lemma far_scores (f : UC) (c : ℝ) (hc : 0 < c) (x a δ : ℝ) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ t : ℝ, 0 < t → t < η →
      ∀ y v : ℝ, δ ≤ |y-x| → f y = (v : Height) →
        v - (c/t)*(x-y)^2 ≤ a := by
  obtain ⟨A, B, hB, hAB⟩ := f.linearUpper
  let C := max 0 (A+B*|x|-a)
  let K := C/δ^2 + B/δ + 1
  have hC : 0 ≤ C := le_max_left _ _
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c/K, div_pos hc hK, ?_⟩
  intro t ht htK y v hy hv
  have hcoeff : K ≤ c/t := by
    apply (le_div_iff₀ ht).mpr
    have h := (lt_div_iff₀ hK).mp htK
    linarith only [h, mul_comm K t]
  have htri : |y| ≤ |x| + |y-x| := by
    calc
      |y| = |x + (y-x)| := by congr 1; ring
      _ ≤ |x| + |y-x| := abs_add_le _ _
  have hv' : v ≤ A+B*|y| := by
    have h := hAB y
    rwa [hv, WithBot.coe_le_coe] at h
  have hC' : A+B*|x|-a ≤ C := le_max_right _ _
  have hv'' : v-a ≤ C+B*|y-x| := by
    nlinarith only [hv', hC', mul_le_mul_of_nonneg_left htri hB]
  let r := |y-x|
  have hr : 0 ≤ r := abs_nonneg _
  have hrδ : δ ≤ r := hy
  have hsq : δ^2 ≤ r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hrδ) (show 0 ≤ r+δ by positivity)]
  have hCdom : C ≤ (C/δ^2)*r^2 := by
    calc
      C = (C/δ^2)*δ^2 := by field_simp
      _ ≤ (C/δ^2)*r^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hBdom : B*r ≤ (B/δ)*r^2 := by
    calc
      B*r = (B/δ)*(δ*r) := by field_simp; ring
      _ ≤ (B/δ)*r^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [pow_two] using mul_le_mul_of_nonneg_right hrδ hr
  have hbound : C+B*r ≤ (c/t)*r^2 := by
    calc
      C+B*r ≤ (C/δ^2)*r^2 + (B/δ)*r^2 := add_le_add hCdom hBdom
      _ ≤ K*r^2 := by dsimp [K]; nlinarith only [sq_nonneg r]
      _ ≤ (c/t)*r^2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
  have hr' : r^2 = (x-y)^2 := by
    dsimp [r]
    rw [sq_abs]
    ring
  rw [hr'] at hbound
  linarith only [hv'', hbound]

lemma local_cut (f g : UC) (c : ℝ) (hc : 0 < c) (x a δ : ℝ) (hδ : 0 < δ)
    (agree : ∀ y : ℝ, |y-x| < δ → f y = g y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (flow c hc t f x ≤ (a : Height) ↔ flow c hc t g x ≤ (a : Height)) := by
  obtain ⟨ηf, hηf, hf⟩ := far_scores f c hc x a δ hδ
  obtain ⟨ηg, hηg, hg⟩ := far_scores g c hc x a δ hδ
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min ηf ηg :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hηf hηg))
  filter_upwards [hp, he] with t ht0 ht
  have htf := (lt_min_iff.mp ht).1
  have htg := (lt_min_iff.mp ht).2
  rw [flow_apply_pos c hc ht0, flow_apply_pos c hc ht0, WithBot.coe_le_coe, WithBot.coe_le_coe,
    envelope_le_iff f (div_pos hc ht0), envelope_le_iff g (div_pos hc ht0)]
  constructor
  · intro h y v hv
    by_cases hnear : |y-x| < δ
    · exact h y v ((agree y hnear).trans hv)
    · exact hg t ht0 htg y v (le_of_not_gt hnear) hv
  · intro h y v hv
    by_cases hnear : |y-x| < δ
    · exact h y v ((agree y hnear).symm.trans hv)
    · exact hf t ht0 htf y v (le_of_not_gt hnear) hv

lemma split_cost (c s t x y z : ℝ) (hs : 0 < s) (ht : 0 < t) :
    c/s*(z-y)^2 + c/t*(x-z)^2 =
      c/(s+t)*(x-y)^2 + (c/s+c/t)*(z-(t*y+s*x)/(s+t))^2 := by
  have hst : s+t ≠ 0 := (add_pos hs ht).ne'
  field_simp [hs.ne', ht.ne', hst]; ring

lemma flow_comp (c : ℝ) (hc : 0 < c) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : UC) :
    flow c hc (s+t) f = flow c hc t (flow c hc s f) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  ext x
  rw [flow_apply_pos c hc (add_pos hs ht), flow_apply_pos c hc ht, WithBot.coe_eq_coe]
  have hk := div_pos hc (add_pos hs ht)
  have hks := div_pos hc hs
  have hkt := div_pos hc ht
  apply le_antisymm
  · apply (envelope_le_iff _ hk _ _).mpr
    intro y v hv
    let z := (t*y+s*x)/(s+t)
    have h1 := score_le_envelope f hks z y v hv
    have h2 := score_le_envelope (flow c hc s f) hkt x z _ (flow_apply_pos c hc hs f z)
    have he := split_cost c s t x y z hs ht
    simp only [z, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at he
    linarith only [h1, h2, he]
  · apply (envelope_le_iff _ hkt _ _).mpr
    intro z bound hz
    rw [flow_apply_pos c hc hs, WithBot.coe_eq_coe] at hz
    rw [← hz, sub_le_iff_le_add]
    apply (envelope_le_iff _ hks _ _).mpr
    intro y v hv
    have h1 := score_le_envelope f hk x y v hv
    have h2 := split_cost c s t x y z hs ht
    have h3 : 0 ≤ (c/s+c/t)*(z-(t*y+s*x)/(s+t))^2 := by positivity
    linarith only [h1, h2, h3]

abbrev Path := ℝ → ℝ → Height

def path (H : Evolution) (f : UC) : Path := fun t x => H t f x

def cut (t x a : ℝ) : Set Path := {p | p t x ≤ (a : Height)}

def finiteCut {n : ℕ} (t : ℝ) (x a : Fin n → ℝ) : Set Path :=
  {p | ∀ i, p ∈ cut t (x i) (a i)}

def barrierCut (t : ℝ) (f : UC) : Set Path :=
  {p | (p t) ∈ Barrier f}

/-- The laws are compared on the observations used in the published conditions. -/
def observationSigma : MeasurableSpace Path :=
  MeasurableSpace.generateFrom
    ({E | ∃ t x a : ℝ, E = cut t x a} ∪ {E | ∃ (t : ℝ) (f : UC), E = barrierCut t f})

lemma measurable_cut (t x a : ℝ) : @MeasurableSet Path observationSigma (cut t x a) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨t, x, a, rfl⟩)

lemma measurable_finiteCut {n : ℕ} (t : ℝ) (x a : Fin n → ℝ) :
    @MeasurableSet Path observationSigma (finiteCut t x a) := by
  letI : MeasurableSpace Path := observationSigma
  have he : finiteCut t x a = ⋂ i, cut t (x i) (a i) := by
    ext p
    simp [finiteCut]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurable_cut t (x i) (a i))

lemma measurable_barrierCut (t : ℝ) (f : UC) :
    @MeasurableSet Path observationSigma (barrierCut t f) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, f, rfl⟩)

noncomputable def diracLaw (m : MeasurableSpace Path) (p : Path) : @Measure Path m :=
  @Measure.dirac Path m p

noncomputable def probability (p : Path) (E : Set Path) : ℝ :=
  (diracLaw observationSigma p E).toReal

lemma dirac_eq_indicator (m : MeasurableSpace Path) (p : Path) (E : Set Path)
    (hE : @MeasurableSet Path m E) : diracLaw m p E = E.indicator 1 p := by
  letI : MeasurableSpace Path := m
  exact Measure.dirac_apply' p hE

lemma probability_congr {p q : Path} {E F : Set Path}
    (hE : @MeasurableSet Path observationSigma E) (hF : @MeasurableSet Path observationSigma F)
    (h : p ∈ E ↔ q ∈ F) :
    probability p E = probability q F := by
  classical
  unfold probability
  rw [dirac_eq_indicator _ p E hE, dirac_eq_indicator _ q F hF]
  by_cases he : p ∈ E
  · simp [he, h.mp he]
  · have hq : q ∉ F := fun hq => he (h.mpr hq)
    rw [indicator_of_not_mem he, indicator_of_not_mem hq]

noncomputable def cdf {n : ℕ} (H : Evolution) (f : UC) (t : ℝ) (x a : Fin n → ℝ) : ℝ :=
  probability (path H f) (finiteCut t x a)

def agreeNear {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (f g : UC) : Prop :=
  ∀ i y, |y-x i| < δ → f y = g y

lemma flow_local (c : ℝ) (hc : 0 < c) {n : ℕ} (x a : Fin n → ℝ)
    (f g : UC) (δ : ℝ) (hδ : 0 < δ) (hfg : agreeNear δ x f g) :
    (fun t => |cdf (flow c hc) f t x a - cdf (flow c hc) g t x a|) =o[𝓝[>] 0] (fun t => t) := by
  have hcut : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      (flow c hc t f (x i) ≤ (a i : Height) ↔ flow c hc t g (x i) ≤ (a i : Height)) :=
    eventually_all.mpr (fun i => local_cut f g c hc (x i) (a i) δ hδ (hfg i))
  apply (isLittleO_zero (g' := fun t : ℝ => t) (𝓝[>] (0 : ℝ))).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hcut] with t ht
  have h : cdf (flow c hc) f t x a = cdf (flow c hc) g t x a := by
    apply probability_congr (measurable_finiteCut t x a) (measurable_finiteCut t x a)
    exact ⟨fun h i => (ht i).mp (h i), fun h i => (ht i).mpr (h i)⟩
  simp [h]

/-- The 2021 named conditions, together with the initial value and semigroup identities.
The scaling and translation identities are path equalities for these deterministic laws. -/
structure Admissible (H : Evolution) : Prop where
  initial : ∀ f, H 0 f = f
  composition : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, H (s+t) f = H t (H s f)
  nonzero : ∃ t : ℝ, 0 < t ∧ ∃ (f : UC) (x : ℝ), H t f x ≠ ((0 : ℝ) : Height)
  scaling : ∀ (α : ℝ) (hα : 0 < α) (f : UC),
    (fun t x => scaleHeight α (path H (dilate α hα f) (t/α^3) (x/α^2))) = path H f
  translation : ∀ (u : ℝ) (f : UC),
    (fun t x => path H (translate u f) t (x+u)) = path H f
  skew : ∀ t, 0 < t → ∀ f g,
    probability (path H g) (barrierCut t f) = probability (path H f) (barrierCut t g)
  locality : ∀ (n : ℕ) (x a : Fin n → ℝ) (f g : UC) (δ : ℝ), 0 < δ →
    agreeNear δ x f g →
    (fun t => |cdf H f t x a - cdf H g t x a|) =o[𝓝[>] 0] (fun t => t)

def linearInput : UC where
  val x := (x : Height)
  usc := by
    intro x a ha
    induction a using WithBot.recBotCoe
    · exact (not_lt_of_ge bot_le ha).elim
    · have h := Iio_mem_nhds (WithBot.coe_lt_coe.mp ha)
      filter_upwards [h] with y hy
      exact WithBot.coe_lt_coe.mpr hy
  linearUpper := ⟨0, 1, zero_le_one, by intro x; simpa using le_abs_self x⟩
  finiteSomewhere := ⟨0, 0, rfl⟩

lemma flow_linear (c : ℝ) (hc : 0 < c) :
    flow c hc 1 linearInput 0 = ((1/(4*c) : ℝ) : Height) := by
  rw [flow_apply_pos c hc one_pos, div_one, WithBot.coe_eq_coe]
  apply le_antisymm
  · apply (envelope_le_iff linearInput hc _ _).mpr
    intro y v hv
    change (y : Height) = (v : Height) at hv
    rw [WithBot.coe_eq_coe] at hv
    subst v
    have hs := mul_nonneg hc.le (sq_nonneg (y-1/(2*c)))
    have he : c * (y-1/(2*c))^2 = c*y^2-y+1/(4*c) := by field_simp; ring
    rw [he] at hs
    nlinarith only [hs]
  · have he := score_le_envelope linearInput hc 0 (1/(2*c)) (1/(2*c)) rfl
    have hcalc : 1/(2*c) - c*(0-1/(2*c))^2 = 1/(4*c) := by field_simp; ring
    rwa [hcalc] at he

theorem flow_admissible (c : ℝ) (hc : 0 < c) : Admissible (flow c hc) where
  initial := flow_zero c hc
  composition := flow_comp c hc
  nonzero := by
    refine ⟨1, one_pos, linearInput, 0, ?_⟩
    rw [flow_linear c hc]
    intro he
    exact (show 0 < (1:ℝ)/(4*c) by positivity).ne' (WithBot.coe_eq_coe.mp he)
  scaling := by
    intro α hα f
    funext t x
    exact flow_scale c hc α hα t x f
  translation := by
    intro u f
    funext t x
    exact flow_translate c hc t x u f
  skew := by
    intro t ht f g
    apply probability_congr (measurable_barrierCut t f) (measurable_barrierCut t g)
    exact flow_skew_iff c hc ht f g
  locality := by
    intro n x a f g δ hδ hfg
    exact flow_local c hc x a f g δ hδ hfg

/-- A single observable separates the two laws for the same continuous initial profile. -/
theorem distinct_laws (m : MeasurableSpace Path)
    (hE : @MeasurableSet Path m (cut 1 0 (1/6))) :
    diracLaw m (path (flow 1 one_pos) linearInput) ≠
      diracLaw m (path (flow 2 (by norm_num)) linearInput) := by
  classical
  let E := cut 1 0 (1/6)
  have h₁ : path (flow 1 one_pos) linearInput ∉ E := by
    change ¬ flow 1 one_pos 1 linearInput 0 ≤ ((1/6 : ℝ) : Height)
    rw [flow_linear, WithBot.coe_le_coe]
    norm_num
  have h₂ : path (flow 2 (by norm_num)) linearInput ∈ E := by
    change flow 2 (by norm_num) 1 linearInput 0 ≤ ((1/6 : ℝ) : Height)
    rw [flow_linear, WithBot.coe_le_coe]
    norm_num
  intro hlaw
  have h := congrArg (fun μ : @Measure Path m => μ E) hlaw
  have hEm : @MeasurableSet Path m E := hE
  change (diracLaw m _) E = (diracLaw m _) E at h
  rw [dirac_eq_indicator _ _ _ hEm, dirac_eq_indicator _ _ _ hEm,
    indicator_of_not_mem h₁, indicator_of_mem h₂, Pi.one_apply] at h
  exact zero_ne_one h

/-- No candidate law, even one coming from a random field, can be the unique law
with the stated properties. The candidate need not be constructed or assumed admissible. -/
theorem published_remark_4_12_nonunique (m : MeasurableSpace Path)
    (hE : @MeasurableSet Path m (cut 1 0 (1/6))) :
    ¬ ∃ K : UC → @Measure Path m,
      ∀ H : Evolution, Admissible H → ∀ f, diracLaw m (path H f) = K f := by
  rintro ⟨K, hK⟩
  have h₁ := hK (flow 1 one_pos) (flow_admissible 1 one_pos) linearInput
  have h₂ := hK (flow 2 (by norm_num)) (flow_admissible 2 (by norm_num)) linearInput
  exact distinct_laws m hE (h₁.trans h₂.symm)

theorem published_remark_4_12_disproved :
    ¬ ∃ K : UC → @Measure Path observationSigma,
      ∀ H : Evolution, Admissible H → ∀ f, diracLaw observationSigma (path H f) = K f :=
  published_remark_4_12_nonunique observationSigma (measurable_cut 1 0 (1/6))

#print axioms flow_admissible
#print axioms distinct_laws
#print axioms published_remark_4_12_nonunique
#print axioms published_remark_4_12_disproved

end KPZ449

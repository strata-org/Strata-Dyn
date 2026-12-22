/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Models
public import StrataDyn.ContractSem.AgreeProps
public import StrataDyn.ContractSem.FreeProps
public import StrataDyn.ContractSem.Coverage
public import StrataDyn.ContractSem.Eval

set_option autoImplicit false

/-!
# Properties of theories, models and verdicts

* `OpenKeyAgree.ruleKeyAgree`: where the machine's open operation agrees with an open declaration,
  it agrees laxly with the pure wrapper of every value that keeps the fixed results.
* **`Theory.agrees`**: every model of a theory agrees with its machine (`T.Agrees T.full`).
* Verdicts over a family: `Refuted.not_verified`, `Verified.mono`, `Verified.image_iff`,
  **`Verified.of_covers`** (a verdict carried through coverage in every member), and the link
  theorem over families, `Verified.link_site` and `Verified.link_families`.
* `not_headFailsAt_self`: a head invariant conditional on itself never fails.
* `Sys.SafeAt.of_detN_heads`, `Sys.SafeAt.of_detN`: in the whole program, an obligation is safe
  if every admitted run is deterministic to a completion and no owed head invariant can fail.
* Preconditions of one clause: `preVerdict_one`, `not_pre_of_one`, `not_reqDecided_of_one`,
  `reqDecided_of_one`.
* Verdicts of a module: `Refuted.not_moduleVerified`, `Theory.ModuleVerified.mono`,
  `ClauseModes.of_wf`, `Theory.RequiresDecided.of_noRequires`, and
  **`Theory.ModuleVerified.of_covers`**.
* Operands: `Fn.app?_ofPayload`, `Fn.tags_of_app?`, `payload?_isSome`, `dynsOf_of_payload?`,
  `payload?_dynsOf`, `implBegin_ofPayload`, `implBegin_pure_ofPayload`, `implBegin_sem_ofPayload`,
  `tags_of_payload?`, `Op.begin_ofPayload`, `Shape.app?_plain`, `ValRel.dyns_tags`,
  `payload?_rel`, `implBegin_tags`, `openOp_begin`.
-/

namespace Strata.Dyn.ContractSem

open Exec

public section

/-! ## Operands -/

section
variable {I : Ty → Type}

/-- A curried function applies only to operands of its tags. -/
theorem Fn.tags_of_app? {X : Type} :
    ∀ (ts : List Ty) (f : Fn I X ts) (vs : List (Dyn I)) (x : X), Fn.app? ts f vs = some x →
      vs.map (·.1) = ts
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp [Fn.app?] at h
  | _ :: _, _, [], _, h => by simp [Fn.app?] at h
  | t :: ts, f, v :: vs, x, h => by
    unfold Fn.app? at h
    split at h
    · next hv => simp only [List.map_cons, hv, Fn.tags_of_app? ts _ vs x h]
    · exact absurd h (by simp)

/-- **A curried function of a payload applies to the operands that form a payload.** -/
theorem Fn.app?_ofPayload {R : Type} :
    ∀ (ts : List Ty) (k : Payload (ts.map I) → R) (vs : List (Dyn I)),
      Fn.app? ts (Fn.ofPayload ts k) vs = (payload? ts vs).map k
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | [_], _, [] => rfl
  | [t], k, v :: vs => by
    cases vs with
    | nil =>
      simp only [Fn.app?, payload?]
      split <;> rfl
    | cons w ws =>
      simp only [Fn.app?, payload?]
      split <;> rfl
  | _ :: _ :: _, _, [] => rfl
  | t :: t' :: ts, k, v :: vs => by
    simp only [Fn.ofPayload, Fn.app?, payload?]
    split
    · rw [Fn.app?_ofPayload (t' :: ts), Option.map_map]
      rfl
    · rfl

/-- Operands of the payload's tags form a payload. -/
theorem payload?_isSome : ∀ (ts : List Ty) (vs : List (Dyn I)), vs.map (·.1) = ts →
    (payload? ts vs).isSome
  | [], [], _ => rfl
  | [t], [v], h => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    simp [payload?, h]
  | t :: t' :: ts, v :: w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hv, hw, hws⟩ := h
    have hrest := payload?_isSome (t' :: ts) (w :: ws) (by simp [hw, hws])
    simp only [payload?, hv, ↓reduceDIte, Option.isSome_map, hrest]
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => by simp at h

/-- The operands that form a payload are the payload's operands. -/
theorem dynsOf_of_payload? : ∀ (ts : List Ty) (vs : List (Dyn I)) (p : Payload (ts.map I)),
    payload? ts vs = some p → dynsOf ts p = vs
  | [], [], _, _ => rfl
  | [t], [⟨u, x⟩], p, h => by
    simp only [payload?] at h
    split at h
    · next hu => cases hu; cases h; rfl
    · exact absurd h (by simp)
  | t :: t' :: ts, ⟨u, x⟩ :: vs, p, h => by
    simp only [payload?] at h
    split at h
    · next hu =>
      cases hu
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      have hrest := dynsOf_of_payload? (t' :: ts) vs p' hp'
      simp only [dynsOf, Args.ofPayload, Args.toList] at hrest ⊢
      rw [hrest]
    · exact absurd h (by simp)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [payload?] at h
  | [_], _ :: _ :: _, _, h => by simp [payload?] at h

/-- A payload's operands form the payload. -/
theorem payload?_dynsOf : ∀ (ts : List Ty) (p : Payload (ts.map I)),
    payload? ts (dynsOf ts p) = some p
  | [], () => rfl
  | [_], _ => by simp [dynsOf, Args.ofPayload, Args.toList, payload?]
  | t :: t' :: ts, (x, p) => by
    have hrest := payload?_dynsOf (t' :: ts) p
    simp only [dynsOf, Args.ofPayload, Args.toList] at hrest ⊢
    simp [payload?, hrest]

/-- A wrapper of a shape with no variadic applies as its curried function. -/
theorem Shape.app?_plain {X : Type} (args : List Ty) (ret : Option Ty) (succs : List (List Ty))
    (regions : List (List Ty × Ty)) (f : Fn I X args) (vs : List (Dyn I)) :
    Shape.app? { args := args, ret := ret, succs := succs, regions := regions } f vs =
      Fn.app? args f vs := by
  unfold Shape.app?
  simp only [uncurry]
  split
  · rfl
  · next hlen =>
    cases h : Fn.app? args f vs with
    | none => rfl
    | some x => exact absurd (by rw [← Fn.tags_of_app? args f vs x h, List.length_map]) hlen

/-- **A machine wrapper of a payload's function begins with its tree** on the payload's
operands. -/
theorem implBegin_ofPayload {W S : Type} {args : List Ty} {ret : Option Ty}
    (k : Payload (args.map I) → Shape.Tree Exec.Run I W { args := args, ret := ret } S)
    (p : Payload (args.map I)) :
    implBegin (s := { args := args, ret := ret }) (.sem (Fn.ofPayload args k)) (dynsOf args p) =
      some (k p, fun _ => semanticFailure "a rule that does not loop ran again") := by
  simp only [implBegin, Shape.app?_plain, Fn.app?_ofPayload, payload?_dynsOf]
  rfl

/-- **A pure machine wrapper of a payload's function** returns its value at a payload, and doesn't
begin elsewhere. -/
theorem implBegin_pure_ofPayload {W S : Type} {args : List Ty} {ret : Option Ty}
    (k : Payload (args.map I) → Shape.Pure I { args := args, ret := ret }) (vs : List (Dyn I)) :
    implBegin (W := W) (S := S) (s := { args := args, ret := ret }) (.pure (Fn.ofPayload args k)) vs =
      (payload? args vs).map fun p =>
        (pureTreeM _ (k p), fun _ => semanticFailure "a rule that does not loop ran again") := by
  simp only [implBegin, Shape.app?_plain, Fn.app?_ofPayload]
  cases payload? args vs <;> rfl

/-- A machine wrapper of a payload's tree begins with its tree at a payload, and doesn't begin
elsewhere. -/
theorem implBegin_sem_ofPayload {W S : Type} {args : List Ty} {ret : Option Ty}
    (k : Payload (args.map I) → Shape.Tree Exec.Run I W { args := args, ret := ret } S)
    (vs : List (Dyn I)) :
    implBegin (s := { args := args, ret := ret }) (.sem (Fn.ofPayload args k)) vs =
      (payload? args vs).map fun p =>
        (k p, fun _ => semanticFailure "a rule that does not loop ran again") := by
  simp only [implBegin, Shape.app?_plain, Fn.app?_ofPayload]
  cases payload? args vs <;> rfl

/-- Operands that form a payload have its tags. -/
theorem tags_of_payload? {ts : List Ty} {vs : List (Dyn I)} {p : Payload (ts.map I)}
    (h : payload? ts vs = some p) : vs.map (·.1) = ts :=
  Fn.tags_of_app? ts (Fn.ofPayload ts id) vs p (by rw [Fn.app?_ofPayload, h]; rfl)

end

section
variable {I : Ty → Type} {W : Type} {St : Nat × Array Ty → Type} {Γ : Interp}

/-- Related operands have the same tags. -/
theorem ValRel.dyns_tags (R : ValRel I W St Γ) :
    ∀ (vs : List (Dyn I)) (vs' : List (Dyn Γ.I)), R.dyns vs vs' → vs.map (·.1) = vs'.map (·.1)
  | [], [], _ => rfl
  | v :: vs, v' :: vs', ⟨⟨h, _⟩, hvs⟩ => by
    simp only [List.map_cons, h, R.dyns_tags vs vs' hvs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **Related operands form payloads together**, whose operands are related. -/
theorem payload?_rel (R : ValRel I W St Γ) {ts : List Ty} {vs : List (Dyn I)} {vs' : List (Dyn Γ.I)}
    (h : R.dyns vs vs') :
    (payload? ts vs = none ∧ payload? ts vs' = none) ∨
      ∃ p p', payload? ts vs = some p ∧ payload? ts vs' = some p' ∧
        R.dyns (dynsOf ts p) (dynsOf ts p') := by
  have htags := R.dyns_tags vs vs' h
  cases hp' : payload? ts vs' with
  | none =>
    refine .inl ⟨?_, rfl⟩
    cases hp : payload? ts vs with
    | none => rfl
    | some p =>
      have := payload?_isSome ts vs' (htags.symm.trans (tags_of_payload? hp))
      rw [hp'] at this
      cases this
  | some p' =>
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (payload?_isSome ts vs (htags.trans (tags_of_payload? hp')))
    refine .inr ⟨p, p', hp, rfl, ?_⟩
    rw [dynsOf_of_payload? ts vs p hp, dynsOf_of_payload? ts vs' p' hp']
    exact h

end

/-! ## Open operations -/

section
variable {M : Model} {Γ : Interp} {R : Rel M Γ} {i : Nat}
  {ts : Array Ty} {d : OpenDecl Γ.I}

/-- A machine wrapper of a shape with no variadic begins only on operands of its tags. -/
theorem implBegin_tags {W S : Type} {args : List Ty} {ret : Option Ty}
    (impl : Impl Exec.Run M.at.interp W { args := args, ret := ret } S)
    (vs : List (Dyn M.at.interp)) {r} (h : implBegin impl vs = some r) : vs.map (·.1) = args := by
  cases impl with
  | pure f =>
    simp only [implBegin, Shape.app?_plain] at h
    cases hf : Fn.app? args f vs with
    | none => simp [hf] at h
    | some x => exact Fn.tags_of_app? args f vs x hf
  | sem f =>
    simp only [implBegin, Shape.app?_plain] at h
    cases hf : Fn.app? args f vs with
    | none => simp [hf] at h
    | some x => exact Fn.tags_of_app? args f vs x hf
  | loop f again =>
    simp only [implBegin, Shape.app?_plain] at h
    cases hf : Fn.app? args f vs with
    | none => simp [hf] at h
    | some x => exact Fn.tags_of_app? args f vs x hf

/-- **A reading of a payload's function** begins with its tree at a payload, and doesn't begin
elsewhere. -/
theorem Op.begin_ofPayload {St : Type} {args : List Ty} {ret : Option Ty}
    (k : Payload (args.map Γ.I) → Shape.CTree Γ.I Γ.W { args := args, ret := ret } St)
    (vs : List (Dyn Γ.I)) :
    (⟨{ args := args, ret := ret }, .own (Fn.ofPayload args k)⟩ : Op Γ.I Γ.W St).begin vs =
      (payload? args vs).map fun p => (k p, noAgain _) := by
  simp only [Op.begin, Shape.app?_plain, Fn.app?_ofPayload]
  cases payload? args vs <;> rfl

/-- An open operation's wrapper in a model returns the model's value at a payload, and doesn't
apply elsewhere. -/
theorem openOp_begin {St : Type} (val : Payload (d.args.map Γ.I) → Γ.I d.ret)
    (vs : List (Dyn Γ.I)) :
    (openOp (W := Γ.W) (St := St) d val).begin vs =
      (payload? d.args vs).map fun p => (.ret (val p), noAgain d.shape) := by
  simp only [Op.begin, openOp, OpenDecl.shape]
  rw [Shape.app?_plain, Fn.app?_ofPayload]
  cases payload? d.args vs <;> rfl

/-- **The machine's open operation agrees laxly with every model's**: where it agrees with an
open declaration, it agrees laxly with the pure wrapper of every value that keeps the fixed
results.  Where the declaration is open, the machine gaps and the value is the model's; where it is
fixed, the machine returns a related value. -/
theorem OpenKeyAgree.ruleKeyAgree (h : OpenKeyAgree R i ts d)
    (val : Payload (d.args.map Γ.I) → Γ.I d.ret) (hval : ∀ p y, d.fixed p = some y → val p = y) :
    RuleKeyAgree .lax R i ts (openOp d val) := by
  obtain ⟨impl, hw, hst, hrel, -⟩ := h
  refine ⟨impl, hw, fun vs vs' hvs => ?_, fun vs' _ t a hb => ?_⟩
  · change BeginAgree .lax R.toValRel (i, ts) (implBegin (s := d.shape) impl vs) ((openOp d val).begin vs')
    rw [openOp_begin]
    cases hp : payload? d.args vs' with
    | none =>
      cases hm : implBegin impl vs with
      | none => simp [BeginAgree]
      | some r =>
        have htags := (implBegin_tags impl vs hm).symm.trans (R.dyns_tags vs vs' hvs)
        have := payload?_isSome d.args vs' htags.symm
        rw [hp] at this
        exact absurd this (by simp)
    | some p =>
      have hvp : R.dyns vs (dynsOf d.args p) := by rw [dynsOf_of_payload? d.args vs' p hp]; exact hvs
      obtain ⟨t, a, hm, hcase⟩ := hrel vs p hvp
      rw [hm]
      refine ⟨?_, fun x _ _ => (hst x).elim⟩
      revert hcase
      cases hf : d.fixed p with
      | none =>
        rintro ⟨f, rfl, hf'⟩
        exact .gap hf' (.ret _)
      | some y =>
        rintro ⟨x, rfl, hx⟩
        rw [hval p y hf]
        exact .ret hx
  · rw [openOp_begin] at hb
    obtain ⟨p, _, hb⟩ := Option.map_eq_some_iff.mp hb
    cases hb
    exact .ret _

end

/-! ## Theories -/

/-- **Every model of a theory agrees with its machine**: a rule strictly and a logical reading
laxly, as the theory proves; an open operation's wrapper laxly, by `OpenKeyAgree.ruleKeyAgree`
with the model's values; a havoc laxly, as the theory proves. -/
theorem Theory.agrees {env : Env Unit} {M : Exec.Model} (T : Theory env M) : T.Agrees T.full := by
  intro m _ key o h
  obtain ⟨i, ts⟩ := key
  unfold Theory.Model.op at h
  split at h
  · cases h
  · next o' hd =>
    cases h
    simp only [Theory.modeAt, hd]
    exact T.rule_agree i ts _ hd
  · next o' hd =>
    cases h
    simp only [Theory.modeAt, hd]
    exact T.logical_agree i ts _ hd
  · next d hd =>
    split at h
    · next hfree =>
      cases h
      simp only [Theory.modeAt, hd]
      exact (T.open_agree i ts d hd hfree).ruleKeyAgree _ (m.agrees (i, ts) d hd)
    · cases h
  · next t hd =>
    split at h
    · next hfree =>
      cases h
      simp only [Theory.modeAt, hd]
      exact T.havoc_agree i ts t hd hfree
    · cases h


/-! ## Verdicts -/

section
universe u v w u' v' w'
variable {X : Type _} {fam : X → Prop} {sys : X → Sys.{u, v, w}} {o : ∀ x, (sys x).Obl}

/-- **A refuted obligation is not verified**: a member of the family where it fails is not safe. -/
theorem Refuted.not_verified (h : Refuted fam sys o) : ¬ Verified fam sys o := by
  rintro ⟨-, hv⟩
  obtain ⟨x, hx, e, he, ho, hf⟩ := h
  exact hv x hx e he ho hf

/-- **A verdict holds over a non-empty smaller family.** -/
theorem Verified.mono {fam' : X → Prop} (h : Verified fam sys o) (hsub : ∀ x, fam' x → fam x)
    (hne : ∃ x, fam' x) : Verified fam' sys o :=
  ⟨hne, fun x hx => h.2 x (hsub x hx)⟩

/-- **A verdict over the image of a translation** `tr` holds exactly when the image is non-empty
and every translated member is safe. -/
theorem Verified.image_iff {Y : Type _} {famY : Y → Prop} (tr : Y → X) :
    Verified (fun x => ∃ y, famY y ∧ tr y = x) sys o ↔
      (∃ y, famY y) ∧ ∀ y, famY y → (sys (tr y)).SafeAt (o (tr y)) := by
  constructor
  · rintro ⟨⟨_, y, hy, -⟩, hv⟩
    exact ⟨⟨y, hy⟩, fun y hy => hv (tr y) ⟨y, hy, rfl⟩⟩
  · rintro ⟨⟨y, hy⟩, hv⟩
    refine ⟨⟨tr y, y, hy, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hv y hy

/-- **A verdict through coverage**: if each member of the family is covered by a member of another
family in which every obligation of the support is safe, the obligation is verified. -/
theorem Verified.of_covers {Y : Type _} {famB : Y → Prop} {B : Y → Sys.{u', v', w'}}
    (hne : ∃ x, fam x)
    (h : ∀ x, fam x → ∃ y, famB y ∧ ∃ (re : (sys x).Entry → (B y).Entry → Prop)
      (ro : (sys x).Out → (B y).Out → Prop) (support : (sys x).Obl → (B y).Obl → Prop),
      Covers (sys x) (B y) re ro support ∧ ∀ o', support (o x) o' → (B y).SafeAt o') :
    Verified fam sys o := by
  refine ⟨hne, fun x hx d hd ho => ?_⟩
  obtain ⟨y, -, re, ro, support, hc, hs⟩ := h x hx
  exact hc.site ho (fun e o' he hso => hs o' hso e he (hc.owed _ _ ho hso)) d hd

end

/-! ## Verdicts of the whole program -/

section
variable {env : Env Unit} [Dyn.base ≼ env] {α : Type}

/-- **A head invariant conditional on itself never fails**, at every configuration and whatever
the invariant's value: where it is about to run, its guard is the invariant itself, which must be
true for the visit to fail. -/
theorem not_headFailsAt_self {Γ : Interp} {Mod : Module.Raw env α} {H : Heads} {p : Site}
    (hg : p.point ∈ H.guards p) (root : Root Γ Mod) (a : Conf Γ env α) :
    ¬ HeadFailsAt Γ Mod H root a p := by
  rintro ⟨-, hs, r, hr, hguard, hne⟩
  obtain ⟨rq, hrq, hv⟩ := hguard p.point hg
  obtain ⟨fn, path, pt⟩ := p
  obtain ⟨-, -, rfl⟩ := Site.mk.inj hs
  cases (hrq : a.top.invariant? = some rq).symm.trans hr
  exact hne hv

/-- **Safety of runs that are deterministic to a completion**: in the whole program, if no owed
head invariant can fail and the run from every admitted entry is deterministic to a completion,
no owed obligation fails.  Such a run makes no call, so the only activation an entry reaches is
its own. -/
theorem Sys.SafeAt.of_detN_heads {Γ : Interp} {Mod : Module.Raw env α} {law : Law Γ Mod}
    {H : Heads} {roots : Name → Prop}
    (hH : ∀ p, H.owed p → ∀ root (a : Conf Γ env α), ¬ HeadFailsAt Γ Mod H root a p)
    (h : ∀ d, (Whole Γ Mod law H roots).admitted d → ∃ n v s', d.detN n = some (.ended (.done v s')))
    (o : ContractSem.Obl) : (Whole Γ Mod law H roots).SafeAt o := by
  rintro d hd ho ⟨e, via, hr, hf⟩
  obtain ⟨n, v, s', hn⟩ := h d hd
  unfold Entry.detN at hn
  split at hn
  case h_2 => cases hn
  rename_i a ha
  have he : e = d := by
    clear hf
    induction hr with
    | root => rfl
    | call _ ha₀ hrun hc _ ih =>
      subst ih
      rw [ha] at ha₀
      cases ha₀
      exact (Run.not_calling_of_detN n hn hrun hc).elim
  subst he
  cases o with
  | check p =>
    rcases hf with ⟨c, hc⟩ | ⟨w, hw⟩
    · cases Ends.eq_of_detN ha hn hc
    · cases Ends.eq_of_detN ha hn hw
  | head p =>
    obtain ⟨-, a', -, -, hfa⟩ := hf
    exact hH p ho _ a' hfa

/-- **The same, with no owed head invariant.** -/
theorem Sys.SafeAt.of_detN {Γ : Interp} {Mod : Module.Raw env α} {law : Law Γ Mod} {H : Heads}
    {roots : Name → Prop} (hH : ∀ p, ¬ H.owed p)
    (h : ∀ d, (Whole Γ Mod law H roots).admitted d → ∃ n v s', d.detN n = some (.ended (.done v s')))
    (o : ContractSem.Obl) : (Whole Γ Mod law H roots).SafeAt o :=
  Sys.SafeAt.of_detN_heads (fun p ho => absurd ho (hH p)) h o

section
variable {X : Type _} {fam : X → Prop} {Γ : X → Interp} {Mod : Module.Raw env α}
  {law : ∀ x, Law (Γ x) Mod} {H : Heads} {T : Name → Bool} {roots : Name → Prop}

/-- **The link theorem at one obligation, over a family**: the whole program's obligation `o` is
verified if each of its anchorings is verified in the modular reading of `T`, given the link's
premises from every admitted root and roots that are procedures. -/
theorem Verified.link_site {o : Obl}
    (P : ∀ x, fam x → ∀ d, (Whole (Γ x) Mod (law x) H roots).admitted d →
      LinkPremises (Γ x) Mod (law x) T allFns d)
    (hroots : ∀ n, roots n → T n = false)
    (hmod : ∀ o' : Anchored, o'.leaf = o →
      Verified fam (fun x => Modular (Γ x) Mod (law x) H T) (fun _ => o')) :
    Verified fam (fun x => Whole (Γ x) Mod (law x) H roots) (fun _ => o) := by
  refine ⟨(hmod ⟨[], o⟩ rfl).1, fun x hx d hd ho => ?_⟩
  have hc := link_covers (P x hx) hroots
  exact hc.site ho (fun e o' he hs => (hmod o' hs).2 x hx e he (hc.owed _ _ ho hs)) d hd

/-- **The link theorem over families**: if each function is modularly safe in every member of its
own family `famOf f`, every obligation of the whole program is verified over any non-empty family
inside all of them. -/
theorem Verified.link_families (famOf : Name → X → Prop) (hsub : ∀ x, fam x → ∀ f, famOf f x)
    (hne : ∃ x, fam x)
    (P : ∀ x, fam x → ∀ d, (Whole (Γ x) Mod (law x) H roots).admitted d →
      LinkPremises (Γ x) Mod (law x) T allFns d)
    (hroots : ∀ n, roots n → T n = false)
    (hmod : ∀ f x, famOf f x → ModSafe (Γ x) Mod (law x) H T f) (o : Obl) :
    Verified fam (fun x => Whole (Γ x) Mod (law x) H roots) (fun _ => o) :=
  ⟨hne, fun x hx d hd ho =>
    link_safe (P x hx) hroots (fun f => hmod f x (hsub x hx f)) d o hd ho⟩

end

/-! ## Preconditions of one clause -/

section
variable {Γ : Interp} {Mod : Module.Raw env α}

/-- The precondition verdict of a call whose only `requires` clause is `k` is the verdict of `k`'s
value, read in the state `s` of the call. -/
theorem preVerdict_one {c : Invocation Γ Mod} {s : Γ.S} {k : Clause env α}
    (h : c.fn.contract.requires.toList = [k]) :
    preVerdict Γ (den Γ Mod) c s =
      Verdict.ofChecked Γ [(0, den Γ Mod k.region ⟨c.vals, s, s, 0⟩ [])] := by
  simp only [preVerdict, h]; rfl

/-- **A call whose only `requires` clause is not true has no precondition**: where the clause's
truth value is anything but `true` (false, undefined or unsupported), the precondition verdict is
not `.ok`. -/
theorem not_pre_of_one {c : Invocation Γ Mod} {s : Γ.S} {k : Clause env α}
    (h : c.fn.contract.requires.toList = [k])
    (hu : SpecVal.bool Γ (den Γ Mod k.region ⟨c.vals, s, s, 0⟩ []) ≠ .value true) :
    ¬ Pre Γ Mod c s := by
  unfold Pre
  rw [preVerdict_one h]
  simp only [Verdict.ofChecked]
  split
  · exact absurd ‹_› hu
  all_goals simp

/-- **An entry whose only `requires` clause is undefined or unsupported has an undecided
precondition.** -/
theorem not_reqDecided_of_one {e : Entry Γ Mod} {k : Clause env α}
    (h : e.call.fn.contract.requires.toList = [k])
    (hu : den Γ Mod k.region ⟨e.call.vals, e.state, e.state, 0⟩ [] = .undefined ∨
      ∃ w, den Γ Mod k.region ⟨e.call.vals, e.state, e.state, 0⟩ [] = .unsupported w) :
    ¬ ReqDecided Γ Mod e := by
  unfold ReqDecided
  rw [preVerdict_one h]
  rcases hu with hu | ⟨w, hu⟩ <;> rw [hu] <;> simp [Verdict.ofChecked, SpecVal.bool, h, hu]

/-- **An entry whose only `requires` clause is a Boolean has a decided precondition.** -/
theorem reqDecided_of_one {e : Entry Γ Mod} {k : Clause env α} {b : Bool}
    (h : e.call.fn.contract.requires.toList = [k])
    (hb : den Γ Mod k.region ⟨e.call.vals, e.state, e.state, 0⟩ [] =
      .value ⟨Γ.bool, Γ.ofBool b⟩) :
    ReqDecided Γ Mod e := by
  unfold ReqDecided
  rw [preVerdict_one h, hb]
  cases b <;> simp [Verdict.ofChecked, h, hb]

end

/-! ## Verdicts of a module -/

section
variable {M : Exec.Model} {T : Theory env M} {Mod : Module.Raw env α} {law : Law T.base Mod}
  {H : Heads}

/-- **A module with a refuted obligation is not verified.** -/
theorem Refuted.not_moduleVerified {fam : T.Family}
    {o : ∀ m : T.Model, (Whole m.interp Mod (m.law law) H allRoots).Obl}
    (h : Refuted fam (fun m => Whole m.interp Mod (m.law law) H allRoots) o) :
    ¬ T.ModuleVerified Mod law H fam := by
  rintro ⟨-, -, -, -, hv⟩
  obtain ⟨m, hm, e, he, ho, hf⟩ := h
  exact hv m hm (o m) ho e he ho hf

/-- **A module verdict holds over a non-empty smaller family.** -/
theorem Theory.ModuleVerified.mono {fam fam' : T.Family} (h : T.ModuleVerified Mod law H fam)
    (hsub : ∀ m, fam' m → fam m) (hne : ∃ m, fam' m) : T.ModuleVerified Mod law H fam' :=
  ⟨h.1, h.2.1, fun m hm => h.2.2.1 m (hsub m hm), hne, fun m hm => h.2.2.2.2 m (hsub m hm)⟩

/-- **A well-formed module's clauses have their modes.** -/
theorem ClauseModes.of_wf (h : Mod.WF) : ClauseModes Mod :=
  fun f hf => (h.funcs f hf).clauseModes

/-- **A module whose functions have no `requires` clause has its preconditions decided**, over
every family. -/
theorem Theory.RequiresDecided.of_noRequires (fam : T.Family)
    (h : ∀ f ∈ Mod.funcs, f.contract.requires = #[]) : T.RequiresDecided Mod fam := by
  intro m _ e _ _
  have hr : e.call.fn.contract.requires = #[] := h _ (Array.getElem_mem _)
  simp [ReqDecided, preVerdict, hr, Verdict.ofChecked]

/-- **A module verdict through coverage**: a module is verified over a non-empty family if each
member's whole program is covered by the whole program of a member of a verified family of another
module, given its own refusals, clause modes and preconditions. -/
theorem Theory.ModuleVerified.of_covers {env' : Env Unit} [Dyn.base ≼ env'] {α' : Type}
    {M' : Exec.Model} {T' : Theory env' M'} {Mod' : Module.Raw env' α'} {law' : Law T'.base Mod'}
    {H' : Heads} {fam : T.Family} {fam' : T'.Family} (hv : T'.ModuleVerified Mod' law' H' fam')
    (href : T.refuses Mod = false) (hcm : ClauseModes Mod) (hreq : T.RequiresDecided Mod fam)
    (hne : ∃ m, fam m)
    (hcov : ∀ m, fam m → ∃ m', fam' m' ∧
      ∃ (re : (Whole m.interp Mod (m.law law) H allRoots).Entry →
          (Whole m'.interp Mod' (m'.law law') H' allRoots).Entry → Prop)
        (ro : (Whole m.interp Mod (m.law law) H allRoots).Out →
          (Whole m'.interp Mod' (m'.law law') H' allRoots).Out → Prop)
        (support : (Whole m.interp Mod (m.law law) H allRoots).Obl →
          (Whole m'.interp Mod' (m'.law law') H' allRoots).Obl → Prop),
        Covers (Whole m.interp Mod (m.law law) H allRoots)
          (Whole m'.interp Mod' (m'.law law') H' allRoots) re ro support) :
    T.ModuleVerified Mod law H fam := by
  refine ⟨href, hcm, hreq, hne, fun m hm o ho d hd _ => ?_⟩
  obtain ⟨m', hm', re, ro, support, hc⟩ := hcov m hm
  exact hc.safe (fun e o' he ho' => hv.2.2.2.2 m' hm' o' ho' e he ho') d o hd ho

end

end

end

end Strata.Dyn.ContractSem

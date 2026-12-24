module

public import DCH.JoinDelete.CheckedVisit
import Mathlib.Tactic

/-! The recursive Join–Delete algorithm of §3.2, including extractor
checks inside recursive visits and inside movements between leaves. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

inductive CheckedRun {σ} (ops : Operations σ) (live : Point → Bool) (f : Form)
    (left right : PhysicalStep σ) : PhysicalStep σ
  | finish (raw : PathRun ops left right s p t xs)
      (flush : CleanRun (PathRun ops left right) live t xs [] u out.reverse v d g)
      (check : CheckRun ops f left u z) : CheckedRun ops live f left right s p z out

def CheckedRun.atForm {σ} (ops : Operations σ) (live : Point → Bool) : Form → PhysicalStep σ
  | .leaf => CheckedRun ops live .leaf (fun _ _ _ _ => False) (fun _ _ _ _ => False)
  | .branch check l r => CheckedRun ops live (.branch check l r) (atForm ops live l) (atForm ops live r)

def CheckTotal {σ} (ops : Operations σ) (f : Form) (child : PhysicalStep σ)
    (rep : σ → Inputs → LocatorTable → Prop) (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) : Prop :=
  ∀ s, s.tree.Valid rep → f.Fits false s.tree →
    ∃ z, CheckRun ops f child s z ∧ Settled f rep φ C live s z

private theorem Form.Fits.settle {σ f} {s : Node σ} (h : Form.Fits f false s)
    (no : ¬ f.Needs s) : f.Fits true s := by
  cases f with
  | leaf => cases s <;> exact h
  | branch check l r =>
    cases s with
    | leaf => contradiction
    | fork a b m loc =>
      refine ⟨h.1,h.2.1,fun hc => ?_⟩
      subst check
      obtain ⟨pa,pb,geom,_⟩ := h.2.2 rfl
      exact ⟨pa,pb,geom,fun _ => le_of_not_gt no⟩

private theorem check_keep {σ f ops child rep φ C live} (s : TraversalState σ)
    (ok : s.tree.Valid rep) (hf : f.Fits false s.tree) (no : ¬ f.Needs s.tree) :
    ∃ z, CheckRun ops f child s z ∧ Settled f rep φ C live s z :=
  ⟨s,.keep no,ok,hf.settle no,rfl,Subset.rfl,fun _ h _ => h,le_rfl,le_rfl⟩

theorem check_branch {σ ops rep φ C live f g child} (hs : Spec (σ := σ) ops rep φ C)
    (flag : Bool) (ih : Finishes child f rep φ C live) :
    CheckTotal ops (.branch flag f g) child rep φ C live := by
  intro s valid fit
  by_cases need : (Form.branch flag f g).Needs s.tree
  · obtain ⟨tree,time,units⟩ := s
    cases tree with
    | leaf => contradiction
    | fork a b m loc =>
      cases flag with
      | false => contradiction
      | true =>
        have pb := (fit.2.2 rfl).2.1
        cases b with
        | fork => contradiction
        | leaf X =>
          cases g with
          | leaf => exact checked_recreate hs ih ⟨a,time,units⟩ X m loc valid fit need
          | branch => exact False.elim fit.2.1
  · exact check_keep s valid fit need

/-- Flush all newly visible tombstones before checking the current
extractor. A rebuild has the same outer chain, so the earlier output
locators can be resolved at the base records of the returned points. -/
theorem checked_finish {σ ops rep φ C live f left right}
    (raw : RawTotal (σ := σ) (PathRun ops left right) f rep φ C live)
    (checked : CheckTotal ops f left rep φ C live) :
    Finishes (CheckedRun ops live f left right) f rep φ C live := by
  intro s valid fit p hit
  obtain ⟨t,L,sub,res⟩ := raw s valid fit.weaken p hit
  obtain ⟨A,B,cut⟩ := List.append_of_mem hit
  let allowed := fun u : TraversalState σ => u.tree.Valid rep ∧ f.Fits false u.tree ∧ s.Budget φ C u
  let priced : PhysicalStep σ := fun a q z R =>
    PathRun ops left right a q z R ∧ RawFinished f rep φ C live a q z R
  have total (u : TraversalState σ) (hu : allowed u) (q : Point) (hq : q ∈ UpperChain u.store)
      (_ : live q = false) : ∃ z, allowed z ∧ priced u q z (newlyVisible u.store z.store) ∧
        Removal live u.store z.store q := by
    obtain ⟨z,R,path,one⟩ := raw u hu.1 hu.2.1 q hq
    exact ⟨z,⟨one.valid,one.fits,hu.2.2.trans one.budget⟩,one.report ▸ And.intro path one,one.shrink⟩
  obtain ⟨u,R,v,d,g,hu,flush,chain,alive,subset,keep⟩ :=
    clean_total TraversalState.store live priced allowed total t ⟨res.valid,res.fits,res.budget⟩ L [] A B
      (res.report ▸ res.shrink.splice cut)
  obtain ⟨del,eqR⟩ := res.shrink.after_clean cut chain subset keep
  have paid := flush.flush_units (removalUnits f) (fun _ _ _ _ h => h.2.energy)
  simp only [List.append_nil,List.length_reverse,List.length_nil,Nat.cast_zero,sub_zero] at paid
  obtain ⟨z,run,final⟩ := checked u hu.1 hu.2.1
  have same : vertexFinset z.store = vertexFinset u.store := by
    simpa only [upperChain_toFinset] using congrArg List.toFinset final.chain
  have removal : Removal live s.store z.store p := by
    refine ⟨final.sub.trans del.subset,fun hp => del.absent (final.sub hp),?_⟩
    intro q hq ne hor
    have mem := del.preserve q hq ne hor
    rcases hor with hl | hv
    · exact final.keep q mem hl
    · have vq : q ∈ vertexFinset z.store := same ▸ visible_in_child del.subset mem hv
      exact upperVertices_subset _ (mem_vertexFinset.mp vq)
  have report : R = newlyVisible s.store z.store := by simpa only [newlyVisible,final.chain] using eqR
  have cost := res.energy
  have last := final.energy
  refine ⟨z,R,.finish sub (by simpa using flush.mapStep (g := PathRun ops left right) (fun _ _ _ _ h => h.1)) run,
    final.valid,final.fits,⟨hit,removal,report ▸ alive⟩,report,hu.2.2.trans final.budget,?_⟩
  omega

/-- Every visible physical deletion has a terminating recursive execution
which restores both extractor invariants at every node, preserves exactly
the required live records and satisfies the shared amortized budget. -/
theorem checked_traversal {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (live) (f : Form) :
    Finishes (CheckedRun.atForm ops live f) f rep φ C live := by
  induction f with
  | leaf =>
    apply checked_finish (raw_leaf ops _ _ rep φ C live)
    exact fun s h fit => check_keep s h fit (by simp [Form.Needs])
  | branch flag l r il ir =>
    exact checked_finish (raw_parent hs flag il ir) (check_branch hs flag il)

end DCH.JoinDelete

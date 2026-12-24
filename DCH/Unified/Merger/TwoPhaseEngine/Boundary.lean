module
public import DCH.Unified.Merger.TwoPhaseEngine.Promote
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ColumnRay
variable {t : State} {o h : Heap} {vs pre post : List Loc} {phi : ℕ}
  {x : Data} {sd : Bool} {S V U : Finset Point} {H : Finset Shortcut}

def boundaryRoutine (test : Machine) : Machine := .seq (port 27) test advanceRight

def Advanced (test : Machine) (t : State) (vs : List Loc) (τ : Params)
    (pt : Point) (U : Finset Point) (phi fee : ℕ) (h : Heap) :=
  ∃ (v : ColumnRay.Window), ∃ y r z k, v.all = vs ∧ Exact.Bracket τ v pt ∧
    (boundaryRoutine test).Runs t y k (splitPeak v h) ∧
    Hardware.Audited (boundaryRoutine test) t y k (splitPeak v h) ∧
    Split y.heap r h ∧ Padded y v.right z r ∧ Inversion y pt U ∧
    k + reserve v.right.length z ≤ reserve vs.length phi + fee +
      C_col_free*(1+v.left.length)+17

theorem boundary_runs {v : ColumnRay.Window} {pt : Point} {test : Machine} {fee : ℕ}
    (eq : v.all = vs) (br : Exact.Bracket τ v pt)
    (out : ∃ u l r p z k, test.Runs t u k (splitPeak v h) ∧
      u.heap = l ∪ r ∪ h ∧ l.Disjoint r ∧ (l ∪ r).Disjoint h ∧ Exact.Pair u v l r p z ∧
      k + reserve v.left.length p + reserve v.right.length z ≤
        reserve vs.length phi + fee ∧ Exact.RoofResult u pt U) :
    Advanced test t vs τ pt U phi fee h := by
  obtain ⟨u,l,r,p,z,k,go,heap,dl,df,pair,bill,res⟩ := out
  obtain ⟨y,call,part,tree,sign⟩ := advanceRight_runs pair heap dl df res
  have run := (Routine.seq_runs (port 27) go call).mono le_rfl (max_le le_rfl go.output_size)
  exact ⟨v,y,r,z,_,eq,br,run,Hardware.audited run,part,tree,sign,by omega⟩

theorem establishedAdvance_runs {w : Loc} (live : Direct.Live x h sd)
    (cut : x.lane sd = pre ++ vs ++ post) (tree : Padded t vs phi o) (sp : Split t.heap o h)
    (ptr : (low t).reg 28 = .ptr w.cache) (ca : Shadow.Cache h w) :
    ∀ᶠ τ in levels, ∀ U : Finset Point, (x.lane sd).map (Loc.eval τ) = UpperChain U →
      Exact.Spans vs τ (w.eval τ) →
      Advanced testVerticalPaddedRoutine t vs τ (w.eval τ) U phi (Exact.roofFee true + 8) h := by
  filter_upwards [testVerticalPadded_onSlice live cut tree sp.eq sp.sep ptr ca] with τ run
  intro U chain span
  obtain ⟨v,u,l,r,p,z,k,eq,br,go,hp,dl,df,pair,bill,res⟩ := run U chain span
  exact boundary_runs eq br ⟨u,l,r,p,z,k,go,hp,dl,df,pair,by omega,res⟩

theorem equalityAdvance_runs {a c : Loc} {line : Line} {rec_ : BoundRec} {back : Bool}
    (bound : rec_.line = some line) (live : Direct.Live x h sd)
    (cut : x.lane sd = pre ++ vs ++ post) (tree : Padded t vs phi o) (sp : Split t.heap o h)
    (args : (Exact.Query.mk a c line.a line.b).loaded t)
    (ready : (Exact.Query.mk a c line.a line.b).ready h) :
    ∀ᶠ τ in levels, ∀ (U : Finset Point) (e : EdgeEquality S V H),
      rec_.matches τ back (.equality e) → a.eval τ = e.l → c.eval τ = e.r →
      (Exact.meet ⟨a,c,line.a,line.b⟩ τ).2.2 ≠ 0 →
      (x.lane sd).map (Loc.eval τ) = UpperChain U → Exact.Spans vs τ e.point →
      Advanced testEqualityVerticalRoutine t vs τ e.point U phi (Exact.roofFee false) h := by
  filter_upwards [testEqualityVertical_onSlice (S:=S) (V:=V) (H:=H) (back:=back)
    bound live cut tree sp.eq sp.sep args ready] with τ run
  intro U e m left right den chain span
  obtain ⟨v,u,l,r,p,z,k,eq,br,go⟩ := run U e m left right den chain span
  exact boundary_runs eq br ⟨u,l,r,p,z,k,go⟩

end DCH.Unified.Merger.TwoPhaseEngine

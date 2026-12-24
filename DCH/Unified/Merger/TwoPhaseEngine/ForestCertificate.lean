module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseThread
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


open DisjointCore PerturbCmp DisjointCoreTwoPhase
namespace Refine
variable {τ : Params} {tab : CandidateTable S}
  {js : List (Job S T H)} {ys : List SiteData} {es : List (PhaseEvent S T H)}

def Job.columns (j : Job S T H) : ColumnBand := (j.a.point.1,j.d.point.1)

def Framed (tab : CandidateTable S) (U : Finset Point) (j : Job S T H) :=
  (∃ a b, j.a = .equality a ∧ j.d = .equality b) ∧
  CandidateFrame tab j.a.point j.d.point j.state.rows ∧
  RoofSite S T U H j.a.point.1 j.d.point.1

private theorem snoc {α β : Type} {r : α → β → Prop} {a b x y}
    (tail : List.Forall₂ r a b) (last : r x y) : List.Forall₂ r (a++[x]) (b++[y]) := by
  induction tail with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

theorem Forest.valid (trace : Forest W τ js ys es) :
    ∀ j ∈ js, j.a.Ordered j.d ∧ RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Above U j := by
  induction trace with
  | nil => simp
  | cons valid _ _ _ ih =>
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact valid
    exact ih _ m

theorem Forest.groups (trace : Forest W τ js ys es) (frames : ∀ j ∈ js, Framed tab U j) :
    ∃ (pieces : List (HeldSegment T H tab)) (groups : List (List SiteData)),
      pieces.map Seeding.columns = (js.map Job.columns).reverse ∧ groups.flatten = ys ∧
      pieces.Forall₂ (fun z rows => aligned τ z.cells rows ∧
        SiteBand.Tiling U z.a.point.1 z.b.point.1 (cellBands z.cells) ∧ Second.ReverseRows rows false) groups := by
  induction trace with
  | nil => exact ⟨[],[],rfl,rfl,.nil⟩
  | @cons j js vs zs F log rest valid run rows _ ih =>
    obtain ⟨pcs,gs,cols,flat,aligned⟩ := ih fun j m => frames _ (.tail _ m)
    obtain ⟨⟨a,b,lo,hi⟩,frame,model⟩ := frames j List.mem_cons_self
    rcases j with ⟨z,p,q,u⟩
    change p = _ at lo
    change q = _ at hi
    subst p q
    obtain ⟨cells,al,tile⟩ := run.held model frame rows
    refine ⟨pcs ++ [⟨a,b,cells⟩],gs ++ [vs],?_,?_,snoc aligned ⟨al,tile,Second.reverse_rows run valid.1 rows⟩⟩
    · rw [List.map_append,cols,List.map_cons,List.map_cons,List.reverse_cons];rfl
    simp [flat]

theorem Forest.certified {A B : List Point} {w : EdgeWindows A.toFinset (discretize B.toFinset H)}
    {jobs : List (Job A.toFinset B.toFinset H)} {events}
    (trace : Forest w τ jobs ys events) (chain : A = UpperChain A.toFinset)
    (frames : ∀ j ∈ jobs, Framed (storedRows A chain) (discretize B.toFinset H) j)
    (columns : (jobs.map Job.columns).reverse = realBands A B) : Certified τ A B H ys := by
  obtain ⟨pieces,gs,cols,flat,al⟩ := trace.groups frames
  exact ⟨chain,pieces,gs,cols.trans columns,flat,al.imp (fun _ _ h => ⟨h.1,h.2.1⟩)⟩

end Refine

end DCH.Unified.Merger.TwoPhaseEngine

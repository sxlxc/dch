module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Round
import Mathlib.Tactic

/-! The entry used to price an indexed probe is the predecessor
column of its pivot. Interval search itself is separately accounted. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {out : Triple} {after_ cost : ℕ}
  {q : PayloadQuery j.state j.a j.d} {pending : List SiteData} {later : List Event} {input : Triple}

def Nearest (p : PhaseEvent S T H × Point) :=
  p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1 ∧
  openColumns (UpperChain (discretize T ∅)) p.2.1 p.1.pivot.p.1 = 0

theorem nearest (e : PhaseEvent S T H) (mem : start ∈ ClippedChain T ∅)
    (le : start.1 ≤ e.pivot.p.1) : ∃ p, Nearest (e,p) := by
  let L := UpperChain (discretize T ∅)
  have eq : ClippedChain T ∅ = upperVertices (discretize T ∅) := by
    rw [ClippedChain,upperVertices,discretize_exact]
  rw [eq,←mem_upperChain] at mem
  have ok : (L.toFinset.filter (fun z => z.1 ≤ e.pivot.p.1)).Nonempty :=
    ⟨start,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,le⟩⟩
  obtain ⟨p,mp,bound⟩ := Finset.exists_max_image _ Prod.fst ok
  obtain ⟨ml,hi⟩ := Finset.mem_filter.mp mp
  refine ⟨p,?_,hi,List.countP_eq_zero.mpr ?_⟩
  · rw [eq,←mem_upperChain]
    exact List.mem_toFinset.mp ml
  intro a ma ha
  obtain ⟨left,right⟩ := of_decide_eq_true ha
  exact (bound a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ma,right.le⟩)).not_gt left

def Priced (n : ℕ) (rs : List (Report S T H)) (total : ℕ) :=
  ∃ entries : List (PhaseEvent S T H × Point),
    (entries.map Prod.fst : Multiset _) = reportEvents rs ∧
    (∀ p ∈ entries, Nearest p) ∧
    total ≤ 68*n + (entries.map measured).sum

variable {rs zs : List (Report S T H)} {total : ℕ}

theorem Priced.empty : Priced 0 ([] : List (Report S T H)) 0 :=
  ⟨[],by simp [reportEvents],by simp,by simp⟩

theorem Priced.pause (pay : Priced n rs total) (eq : reportEvents rs = reportEvents zs) :
    Priced (n+1) zs (68+total) := by
  obtain ⟨es,events,starts,bill⟩ := pay
  exact ⟨es,events.trans eq,starts,by omega⟩

theorem Priced.push (pay : Priced n rs total) (e : PhaseEvent S T H)
    (mem : start ∈ ClippedChain T ∅) (le : start.1 ≤ e.pivot.p.1)
    (eq : {e} + reportEvents rs = reportEvents zs)
    (fee : ∀ a, cost ≤ 68 + measured (e,a)) : Priced (n+1) zs (cost+total) := by
  obtain ⟨p,hp⟩ := nearest e mem le
  obtain ⟨es,events,starts,bill⟩ := pay
  refine ⟨(e,p)::es,?_,?_,?_⟩
  · rw [List.map_cons,←Multiset.cons_coe,←Multiset.singleton_add,events]
    exact eq
  · intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact hp
    exact starts _ m
  rw [List.map_cons,List.sum_cons]
  specialize fee p
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward

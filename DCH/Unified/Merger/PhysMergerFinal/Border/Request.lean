module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Access
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


structure Request (x : Data) (sd : Bool) (h base : Heap) (τ : Params) (v : State)
    (u w : Loc) (tab : CandidateTable S) (k : ℕ)
    (jobs : ℕ → Refine.Job S T H) : Prop where
  form : ∃ l d vs handle phi g p q s, jobs =
    fun i => target sd i l d vs handle phi g p q s
  cells : ∀ i, Awaiting x sd h base τ v (jobs i) u w
  span : ∃ u' w' c e, Bracket τ T u u' c ∧ Bracket τ T w' w e ∧
    OpeningSpan T H (jobs 0).a.point.1 (jobs 0).d.point.1 c e k
  west : ∃ v ∈ UpperChain T, v.1 ≤ (jobs 0).a.point.1
  east : ∃ v ∈ UpperChain T, (jobs 0).d.point.1 ≤ v.1
  frame : CandidateFrame tab (jobs 0).a.point (jobs 0).d.point (jobs 0).state.rows

theorem Solved.slower (ok : Solved x sd τ j k o ys n tab base) (le : m ≤ n) :
    Solved x sd τ j k o ys m tab base := by
  refine ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩
  intro I J b pt L old new legal ed sc tgt empty recd
  obtain ⟨A,ch,pay,size_⟩ := ok.2.2.2 legal ed sc tgt empty recd
  exact ⟨A,ch,(Nat.add_le_add_right le _).trans pay,size_⟩

theorem routine_min {R : ℕ} (code : Routine R 10) (start : Store R 10)
    (run : ∃ t n, code.Runs start t n limit) :
    ∃ t n, code.Runs start t n limit ∧
      ∀ {y m}, code.Runs start y m limit → t = y ∧ n ≤ m := by
  obtain ⟨v,c,r⟩ := run
  have existsRun : ∃ n, ∃ y, code.Runs start y n limit := ⟨c,v,r⟩
  obtain ⟨t,rt⟩ := Nat.find_spec existsRun
  refine ⟨t,_,rt,?_⟩
  intro y m ry
  refine ⟨?_,Nat.find_min' existsRun ⟨y,ry⟩⟩
  obtain ⟨_,eq,one,_⟩ := rt.call
  obtain ⟨_,other,two,_⟩ := ry.call
  exact eq.symm.trans ((congrArg code.memory (one.unique two).1).trans other)

end DCH.Unified.Merger.PhysMergerFinal.Border

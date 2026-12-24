module
public import DCH.Unified.Merger.TwoPhaseEngine.CellInvariant
public import DCH.Unified.Merger.MergerCharges.Trees
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

open MergerCharges
variable {j : Job S T H} {js more : List (Job S T H)} {done acc : List SiteData}
  {c : PointCertificate S T H} {i : ℕ} {q : PayloadQuery j.state j.a j.d}

def probes (js : List (Job S T H)) := (js.map Job.budget).sum
def reserve (js : List (Job S T H)) (done : List SiteData) :=
  archiveReserve (js.map Job.z) + archiveReserve done
def opFee := (1+MergerReplace.oracleCost)*(probeFee+129)
def fixedCost := 81 + rayCost 0

def Rebuild (W : EdgeWindows S U) (τ : Params) (js : List (Job S T H)) (done : List SiteData)
    (more : List (Job S T H)) (acc : List SiteData) :=
  ∀ ys es, Forest W τ more ys es → ∃ zs log, Forest W τ js zs log ∧
    zs ++ done = ys ++ acc ∧ js.length + 2*log.length = 1 + (more.length + 2*es.length)

private theorem joinRows {α β : Type} {r : α → β → Prop} {a b c d}
    (l : List.Forall₂ r a b) (h : List.Forall₂ r c d) : List.Forall₂ r (a++c) (b++d) := by
  induction l with
  | nil => exact h
  | cons x _ ih => exact .cons x ih

theorem rebuild_split {y z : SiteData} (free : q.colors.Uncolored (i+1))
    (fits : Fits j c i free.real.2)
    (valid : j.a.Ordered j.d ∧ RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Above U j) : Rebuild W τ (j::js) done
      (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done := by
  intro ys es f
  cases f with
  | cons _ right rp rest =>
    cases rest with
    | cons _ left lp tail =>
      have run := CellTrace.select q free c fits.1 fits.2.1 fits.2.2 left right
      refine ⟨_,_,.cons valid run (joinRows lp rp) tail,by simp [List.append_assoc],?_⟩
      simp only [List.length_append,List.length_cons]
      omega

theorem rebuild_pause {y : SiteData} (stop : PayloadPause q)
    (src : Source x sd τ s j w g n) (ok : Parked x sd τ (Phase.ready s w) t j w y stop) :
    (RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Above U j) →
    Rebuild W τ (j::js) done js (y::done) := by
  intro model ys es f
  obtain ⟨_,_,_,lo,hi,_,pts,_,plain,_⟩ := ok
  have rows : Matches τ (.normal j.a j.d stop.saved) y := ⟨lo,hi,pts,plain⟩
  refine ⟨_,_,.cons ⟨src.ord,model⟩ (.paused stop src.ord src.rows) (.cons rows .nil) f,?_,?_⟩
  · simp
  simp;omega

theorem bill_step {zs : List SiteData}
    (pay : k + archiveReserve zs ≤ siteReserve j.z + probeFee + 129)
    (eq : reserve more acc = archiveReserve zs + reserve js done) :
    TreeBill (reserve (j::js) done) (reserve more acc) k opFee := by
  have b := TreeBill.weighted (p:=siteReserve j.z) (b:=probeFee+129) (by
    rw [←Nat.add_assoc];exact pay : k + archiveReserve zs ≤ _)
  have h := b.frame (reserve js done)
  rw [eq]
  simpa only [opFee,reserve,archiveReserve,List.map_cons,List.sum_cons,Nat.add_assoc] using h

def Fixed (s t : State) := ∀ i : Fin R_core, 10 ≤ i.val → saved t i = saved s i

def Advance (W : EdgeWindows S U) (τ : Params) (P : Context S T H) (limit : ℕ)
    (s : State) (a : Scratch) (js : List (Job S T H)) (done : List SiteData) (fuel : ℕ) :=
  ∃ t b more acc rest cost k, P t more acc rest ∧ probes more < probes js ∧
    LoopRunsTo refineCellRoutine (packed s a) (packed t b) cost limit ∧ Fixed s t ∧
    TreeBill (reserve js done) (reserve more acc) k opFee ∧
    cost + C_slice * rest ≤ k + fixedCost + C_slice * fuel ∧ Rebuild W τ js done more acc

end Refine

end DCH.Unified.Merger.TwoPhaseEngine

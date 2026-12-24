module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCandidate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecChallenge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEmpty
import Mathlib.Tactic

/-! Derive the deep branch from the graph reconstruction and the search charge for the actual replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

open TieBookWrapper (volume)
variable {P : Invariant} {cap : ℕ} {program : Routine WDeliver 10}

abbrev invested (P : Invariant) (I : Inputs) (K : Finset Point) (x : Data) :=
  P.pricing.balance I K x

def Reconstruction (P : Invariant) : Prop :=
  ∀ {D root I K u k h J G b p pkt g f x y a lo hi vs done_ k₁ k₂ ll rr win q u' stream}
      {s t : Whole},
    FundedAt P D root I K u k h x →
    DirStored10 D f (I.points ∪ pkt.toFinset) →
    Supplied D f (s.reg (front 1)) false pkt →
    Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win →
    EmptyIndex y →
    Candidate D root I J K G u u' p x y done_ q ll rr win stream →
    let z := candidate x y ll rr stream
    FundedAt P D root J G u' (invested P J G z) (finalHeap win D I J G u' p q) z

def Invoice (P : Invariant) (cap : ℕ) (D : Directory) (root : ℕ) (I J : Inputs)
    (K G : Finset Point) (u : Name) (p : Point) (pkt : List Point) (x y : Data)
    (done_ : Heap) (k₁ k₂ : ℕ) (ll rr : Option Refit) (win : Hull.Window) : Prop :=
  ∀ {q u' stream}, Candidate D root I J K G u u' p x y done_ q ll rr win stream →
    k₁ + k₂ + invested P J G (candidate x y ll rr stream) ≤
      invested P I K x + cap * (1 + pkt.length + (I.report J).length)

def Prepaid (P : Invariant) (cap : ℕ) (code : Routine WDeliver 10) : Prop :=
  ∀ {D root I K u k h J G b p pkt g f x a lo hi} {s : Whole} (regs : Fin 32 → Word),
    FundedAt P D root I K u k h x →
    Inside root I J K G u b false p pkt h g x a lo hi →
    Split s.heap g f → s.reg (front 0) = .ptr (u p) → s.reg (front 9) = .ptr root →
    Supplied D f (s.reg (front 1)) false pkt →
    ∃ t : Whole, ∃ reg y vs done_ k₁ k₂ ll rr win,
      code.Runs (s.extend regs) (t.extend reg) (104*pkt.length+3500+k₁+k₂)
        (s.size+4*pkt.length+1) ∧
      Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win ∧
      EmptyIndex y ∧
      Invoice P cap D root I J K G u p pkt x y done_ k₁ k₂ ll rr win

def process (code : Routine WDeliver 10) (_flip _side : Bool) :=
  Routine.seq (initial 19) code deliver

theorem controller_room : R_core ≤ WDeliver :=
  DisjointCoreWindow.width.trans (by unfold WDeliver WWhole WFront;omega)

def price (cap : ℕ) := max (cap+3800) (C_spine+6)

theorem controller (restore : Reconstruction P) (charge : Prepaid P cap program) :
    EditRuns P true controller_room (price cap) (process program) := by
  intro D root I K u k h J G b p pkt flip f g x m funds _ ends packed deep edit split ptr top dir input
  obtain ⟨a,lo,hi,inside⟩ := inside_at funds ends packed (deep.mp rfl) edit
  obtain rfl := inside.no_flip
  let s := m.base (R:=WWhole) (K:=32)
  let extra := m.extra (R:=WWhole) (K:=32)
  obtain ⟨t,reg,y,vs,done_,k₁,k₂,ll,rr,win,go,phase,empty,bill⟩ :=
    charge (s:=s) extra funds inside split ptr top input
  rw [show s.extend extra = m from Store.extend_base _] at go
  obtain ⟨q,u',stream,proposal⟩ := phase.candidate D
  have next := restore funds dir input phase empty proposal
  obtain ⟨_,_,_,live,logic,bases,_,ov,_⟩ := next.graph
  obtain ⟨v,core,run,root',out,mask⟩ := phase.candidate_runs proposal live logic bases ov reg
  have bound : (delivered I J p).length ≤ volume I + pkt.length := by
    obtain ⟨_,eq⟩ := ordinaryEdit edit
    rw [←eq,delivered,ite_eq_right (by rw [eq];exact inside.gone)]
    exact (MergerCharges.report_space (side:=b) (p:=p)).trans (by unfold volume;omega)
  have budget := bill proposal
  have time := Nat.mul_le_mul_right (1+pkt.length+(I.report J).length)
    (show cap+3800 ≤ price cap from le_max_left ..)
  have gone : delivered I J p = I.report J := ite_eq_right inside.gone
  have space := Nat.mul_le_mul_right (volume I+pkt.length)
    (show C_spine+6 ≤ price cap from le_max_right ..)
  have full := Routine.seq_runs (initial 19) go run
  refine ⟨v,u',_,core,_,full.mono le_rfl ?_,root',⟨_,_,next,next.layout,proposal.tags,mask⟩,
    out,proposal.keep,?_⟩
  · have old : s.size = h.keys.card + f.keys.card := by
      change m.heap.keys.card = _
      rw [split.size,packed.keys]
    have first := funds.rep.live_space
    have sz := phase.size
    have min : 1 ≤ volume I := by unfold volume;omega
    rw [Nat.add_mul,Nat.mul_add C_spine] at space
    omega
  rw [funds.amount,gone]
  rw [Nat.add_mul] at time
  unfold invested at budget ⊢
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

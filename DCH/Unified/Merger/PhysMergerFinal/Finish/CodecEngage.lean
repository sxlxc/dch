module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCapture
import Mathlib.Tactic

/-! Patch the two physical search lanes temporarily, resolve the damaged crossings, then remove every temporary pointer. -/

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

variable {patched : Heap} {jump : Bypasses}


variable {old : Data} {words regs : Fin 32 → Word}

variable (w : Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words)

structure Installed (y : Data) (J : Inputs) (G : Finset Point) (words : Fin 32 → Word)
    (start final : Heap) (jump : Bypasses) : Prop where
  put : (Cost.patch false).Runs ⟨words,start⟩ ⟨words,final⟩ 950 start.keys.card
  keys : final.keys = start.keys
  tagged : ∀ d, Tagged final (y.lane d) (jump d)
  rest : ∀ i, DisjointCoreBack.Away y i → final.lookup i = start.lookup i
  safe : ∀ᶠ τ in levels, Protected (temp y jump) τ (painted τ J G)
  undo : (Cost.patch true).Runs ⟨words,final⟩ ⟨words,start⟩ 950 start.keys.card

abbrev bridgeBank := Banks.right WWhole 32
def cycle := Routine.seq (initial 19) (RegisterMap.program (Cost.patch false) bridgeBank)
  (.seq (initial 19) ((RegisterMap.program survey (Banks.right WFront WSlate)).bank 32)
    (RegisterMap.program (Cost.patch true) bridgeBank))

include w

theorem Departed.cycle_runs (active : Installed y J G words t.heap patched jump) :
    ∃ v : Whole, ∃ k₁ k₂,
      cycle.Runs (t.extend words) (v.extend words) (2553+k₁+k₂) (t.size+3) ∧
      Surveyed root I J K G u b p pkt h g f s v x y a lo hi vs done_ k₁ k₂ ∧
      Saved x (temp y jump) J G a.pivot false (extraView v) k₁ (Measured patched J.points) ∧
      Saved x (temp y jump) J G a.pivot true (extraView v) k₂ (Measured patched J.points) := by
  obtain ⟨old,tab,patch,e,stage,lane,cuts⟩ := w.prior
  have rest : Rest y done_ patched :=
    fun i off _ rd => (active.rest i off).trans (stage.split.read rd)
  have ready := stage.patch_ready lane w.ready rest active.tagged active.safe
  let z : Slate := ⟨extraView t,patched⟩
  obtain ⟨v,k₁,k₂,run,hp,zero,west,east⟩ :=
    ready.survey_runs (s:=z) (fun _ _ rd => rd) w.null w.slots
  change v.heap = patched at hp
  let m := Banks.store (frontView t).reg v.reg t.heap
  have start : Banks.store (frontView t).reg z.reg patched = { t with heap := patched } :=
    Store.extend_base ({ t with heap := patched } : Whole)
  have put := Banks.right_runs (a:=t.reg) active.put
  have go := Banks.right_runs (a:=(frontView t).reg) run
  rw [start,hp] at go
  have close := Banks.right_runs (a:=m.reg) active.undo
  have step := Routine.seq_runs (initial 19) ((RegisterMap.program survey
    (Banks.right WFront WSlate)).bank_runs words go) close
  have full := Routine.seq_runs (initial 19) put step
  have eq : frontView m = frontView t := Store.base_extend ..
  have reg : extraView m = v.reg := funext (Banks.right_reg (frontView t).reg v.reg t.heap)
  have size : z.size = t.size := congrArg Finset.card active.keys
  refine ⟨m,k₁,k₂,full.mono (by omega) ?_,⟨⟨old,tab,patch,e,?_,lane,cuts⟩,w.ready,?_,?_,?_⟩,?_,?_⟩
  · change max t.size (max (z.size+3) t.size) ≤ _
    omega
  · rw [eq];exact stage
  · exact (congrFun reg _).trans zero
  · rw [reg];exact west.drop.restore
  · rw [reg];exact east.drop.restore
  · rw [reg];exact west
  rw [reg];exact east

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

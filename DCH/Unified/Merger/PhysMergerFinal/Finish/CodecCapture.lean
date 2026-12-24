module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEmpty
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Program
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Compressed
import Mathlib.Tactic

/-! Log the damaged bypass endpoints before releasing the covered pivot. -/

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

def remember := Banks.feed (Routine.skip WWhole 10) Cost.capture (front 0) 0
def remove := Routine.seq (front 19) (save.toRoutine (front 19)) (unhook.bank WSlate)
def depart := Routine.seq (initial 19) remember (remove.bank 32)

structure Departed (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap) (s t : Whole) (x y : Data)
    (a : Anchors) (lo hi : Loc) (vs : List Loc) (done_ : Heap) (words : Fin 32 → Word) : Prop where
  prior : ∃ old tab patch e,
    Unhooked root I J K G u b p pkt h g f (frontView s) (frontView t) x old a lo hi tab patch vs e done_ ∧
    y.lane = old.lane ∧ y.cuts = old.cuts
  ready : Prepared root I J K G u b p pkt h g x y a lo hi vs done_
  empty : EmptyIndex y
  recorded : Cost.Recorded words x lo a.pivot hi
  null : t.reg (port 6) = .nil
  slots : ∀ d, Slot x a.pivot d (t.reg (port (ownerSlot d)))

theorem Inside.remember_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (front 0) = .ptr (u p)) (regs : Fin 32 → Word) :
    ∃ words, remember.Runs (s.extend regs) (s.extend words) 203 s.size ∧
      Cost.Recorded words x lo a.pivot hi := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  obtain ⟨_,_,_,live,ov⟩ := post.full w.complete
  let z : Cost.Bank := (⟨regs,s.heap⟩ : Cost.Bank).put 0 (s.reg (front 0))
  have pos : z.reg 0 = .ptr a.pivot.addr := by simp [z,Store.put,ptr,w.pointer]
  obtain ⟨t,run,hp,ok⟩ := Cost.capture_compressed (s:=z) live ov post.logical post.near
    w.packed sp pos
  have go := Banks.feed_runs (b:=regs) (front 0) 0 (Routine.skip_runs s) run
  change t.heap = s.heap at hp
  rw [hp] at go
  exact ⟨_,go.mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl)),ok⟩

theorem Inside.depart_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (nil : EmptyIndex x) (sp : Split s.heap g f) (ptr : s.reg (front 0) = .ptr (u p))
    (top : s.reg (front 9) = .ptr root) (input : Supplied D f (s.reg (front 1)) false pkt)
    (regs : Fin 32 → Word) :
    ∃ t : Whole, ∃ words y vs done_,
      depart.Runs (s.extend regs) (t.extend words) (104*pkt.length+794) (s.size+4*pkt.length+1) ∧
      Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words := by
  obtain ⟨words,prep,recorded⟩ := w.remember_runs sp ptr regs
  obtain ⟨r,first,zero,slots⟩ := w.save_runs sp ptr
  obtain ⟨v,m,tab,patch,vs,e,done_,go,phase⟩ :=
    w.unhook_runs (s:=frontView s) sp ptr top input
  obtain ⟨y,lane,cuts,ready,empty⟩ := phase.unjumped nil
  have mid := Routine.seq_runs (front 19) first (unhook.bank_runs r go)
  have final := Routine.seq_runs (initial 19) prep (remove.bank_runs words mid)
  have size : (frontView s).size = s.size := rfl
  refine ⟨_,_,_,_,_,final.mono (by omega) (by omega),⟨m,tab,patch,e,?_,lane,cuts⟩,
    ready,empty,recorded,(Banks.right_reg v.reg r v.heap _).trans zero,?_⟩
  · rw [show frontView (v.extend r) = v from Store.base_extend ..]
    exact phase
  intro d
  rw [show (v.extend r).reg _ = _ from Banks.right_reg v.reg r v.heap (aux (ownerSlot d))]
  exact slots d

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

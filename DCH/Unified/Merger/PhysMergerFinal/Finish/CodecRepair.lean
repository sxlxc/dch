module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLoadBoth
import Mathlib.Tactic

/-! The combined replacement, two guarded searches and in-place owner repair preserve the compressed encoding. -/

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

def dressed (l r : Option Refit) (h : Heap) := Applied (Applied h l) r

@[simp] theorem dressed_keys (l r : Option Refit) (h : Heap) : (dressed l r h).keys = h.keys := by
  cases l <;> cases r <;> simp [dressed,Applied]

theorem dressed_mask (l r : Option Refit) (mask : Compressed y h g) :
    Compressed y (dressed l r h) (dressed l r g) := by
  cases l <;> cases r <;> simp only [dressed,Applied]
  all_goals repeat' first | exact mask | apply Refit.packed

def ports (s : Whole) (win : Hull.Window) :=
  s.reg (front 6) = .ptr win.pre ∧ s.reg (front 7) = .ptr win.post ∧
    s.reg (front 8) = win.head ∧ s.reg (front 9) = .ptr win.root

theorem Surveyed.ports (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂) :
    ∃ win, Interval x root (u p) g win ∧ Codec.ports t win := by
  obtain ⟨_,_,_,_,phase,_⟩ := w.phase
  obtain ⟨_,_,⟨prior,_⟩,_,_,_,same⟩ := phase.prior
  obtain ⟨win,iv,pre,post,head⟩ := prior.window
  exact ⟨win,iv,(congrFun same _).trans pre,(congrFun same _).trans post,
    (congrFun same _).trans head,(congrFun same _).trans
      (prior.rootOut.trans (congrArg Word.ptr iv.rootAt.symm))⟩

def tieAll := RegisterMap.program retieBoth (Banks.right WFront WSlate)

structure Repaired (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap) (s t : Whole) (x y : Data)
    (a : Anchors) (lo hi : Loc) (vs : List Loc) (done_ : Heap) (k₁ k₂ : ℕ)
    (l r : Option Refit) (win : Hull.Window) : Prop where
  prior : ∃ z, Surveyed root I J K G u b p pkt h g f s z x y a lo hi vs done_ k₁ k₂ ∧
    Planned x y J G a.pivot false (extraView z) k₁ done_ l ∧
    Planned x y J G a.pivot true (extraView z) k₂ done_ r
  split : Split t.heap (dressed l r done_) f
  size : t.size+4 = s.size+4*pkt.length
  window : Interval x root (u p) g win
  held : ports t win

theorem Surveyed.tieAll_runs
    (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂) :
    ∃ z l r win, tieAll.Runs t z 67 t.size ∧
      Repaired root I J K G u b p pkt h g f s z x y a lo hi vs done_ k₁ k₂ l r win := by
  obtain ⟨l,left⟩ := w.refit w.left
  obtain ⟨r,right⟩ := w.refit w.right
  obtain ⟨_,_,_,_,phase,_⟩ := w.phase
  let start : Slate := ⟨extraView t,t.heap⟩
  obtain ⟨v,run,sp,_,sz⟩ := retieBoth_runs (s:=start) phase.split w.null left right
  have go := Banks.right_runs (a:=(frontView t).reg) run
  rw [show Banks.store (frontView t).reg start.reg start.heap = t from Store.extend_base _] at go
  obtain ⟨win,iv,pre,post,head,top⟩ := w.ports
  refine ⟨_,l,r,win,go,⟨t,w,left,right⟩,sp,?_,iv,?_⟩
  · change v.size+4 = _
    rw [sz]; exact phase.size
  unfold Codec.ports front
  simp only [Banks.left_reg]
  exact ⟨pre,post,head,top⟩

def repair := Routine.seq (front 19) findBoth tieAll

theorem Inside.repair_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (front 0) = .ptr (u p))
    (top : s.reg (front 9) = .ptr root) (input : Supplied D f (s.reg (front 1)) false pkt) :
    ∃ t y vs done_ k₁ k₂ l r win,
      repair.Runs s t (104*pkt.length+1310+k₁+k₂) (s.size+4*pkt.length+1) ∧
        Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ l r win := by
  obtain ⟨m,y,vs,done_,k₁,k₂,go,prior⟩ := w.findBoth_runs sp ptr top input
  obtain ⟨t,l,r,win,run,out⟩ := prior.tieAll_runs
  exact ⟨_,_,_,_,_,_,_,_,_,(Routine.seq_runs _ go run).mono (by omega)
    (max_le le_rfl go.output_size),out⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

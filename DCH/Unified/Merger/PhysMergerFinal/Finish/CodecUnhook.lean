module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRecord
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTag
import Mathlib.Tactic

/-! Disconnect both damaged contact records and bypass arcs without withdrawing their crossing sites. -/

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

open Crossing
variable {s t : FrontMem}

def prepare := Routine.seq (arg 19) record (beginLane.bank 124)

def Prior (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap) (s t : FrontMem)
    (x y : Data) (a : Anchors) (lo hi : Loc) (tab : IncidentTable)
    (patch : Heap) (vs : List Loc) (e : Option Endpoints) : Prop :=
  Started root I J K G u b p pkt h g f (frontBase s) (frontBase t) x ∧
  Snapshot x lo a.pivot hi root (extraState t).reg ∧
  ∃ v, v.heap = s.heap ∧ v.reg (main 1) = s.reg (arg 1) ∧
    Linked root I J K G u b p pkt h g f v (frontBase t) x y a lo hi tab patch vs e

theorem Inside.prepare_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (arg 0) = .ptr (u p))
    (top : s.reg (arg 9) = .ptr root) (input : Supplied D f (s.reg (arg 1)) false pkt) :
    ∃ t y tab patch vs e, prepare.Runs s t (104*pkt.length+220) (s.size+4*pkt.length+1) ∧
      Prior root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e := by
  obtain ⟨r,before,fixed,snap⟩ := record_runs w sp ptr top
  obtain ⟨win,shape⟩ := w.window
  obtain ⟨v,run,hp,pk,reg,l,r',head,hd⟩ := capture_runs (s:=frontBase s) sp shape ptr top
  obtain ⟨z,y,tab,patch,vs,e,go,out⟩ := w.replaceLane_runs (s:=v) (hp.symm ▸ sp) reg
    (show Supplied D f (v.reg (main 1)) false pkt by rw [pk];exact input)
  have keep (i : Fin 124) (hi : i.val < 2 ∨ 4 < i.val) :
      z.reg (main (Fin.castAdd 16 i)) = v.reg (main (Fin.castAdd 16 i)) := out.keep i hi
  have first : beginLane.Runs (frontBase s) z (104*pkt.length+151) (s.size+4*pkt.length+1) :=
    (Routine.seq_runs (main 19) run go).mono (by omega)
      (max_le (by change s.size ≤ _;omega) (by rw [Store.size,hp];rfl))
  have started : Started root I J K G u b p pkt h g f (frontBase s) z x :=
    ⟨⟨win,shape,(keep 6 (by decide)).trans l,(keep 7 (by decide)).trans r',
      (keep 8 (by decide)).trans head⟩,
      ptr,top,(keep 9 (by decide)).trans hd,((keep 1 (by decide)).trans pk).symm,
      v,_,a,lo,hi,_,_,_,_,hp,pk,out⟩
  let t := z.extend (r.extra (R:=140+R_win) (K:=124))
  have second := beginLane.bank_runs (r.extra (R:=140+R_win) (K:=124)) first
  rw [←fixed] at second
  unfold frontBase at second
  rw [Store.extend_base] at second
  have base : frontBase t = z := Store.base_extend ..
  refine ⟨t,y,tab,patch,vs,e,(Routine.seq_runs (arg 19) before second).mono
    (by omega) (max_le (by omega) le_rfl),base.symm ▸ started,?_,v,hp,pk,?_⟩
  · rw [show (extraState t).reg = _ from extra_extend z r];exact snap
  rw [base];exact out

def unhook := Routine.seq (arg 19) prepare
  (RegisterMap.program ((disconnect false).toRoutine 0) extraPort)

structure Unhooked (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap) (s t : FrontMem)
    (x y : Data) (a : Anchors) (lo hi : Loc) (tab : IncidentTable)
    (patch : Heap) (vs : List Loc) (e : Option Endpoints) (owned : Heap) : Prop where
  prior : ∃ r final, Prior root I J K G u b p pkt h g f s r x y a lo hi tab patch vs e ∧
    Split r.heap final f ∧ Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final ∧
    Blanked final owned (damageMask x a.pivot false tab (extraState r).reg) ∧
    (frontBase t).reg = (frontBase r).reg
  split : Split t.heap owned f
  snapshot : Snapshot x lo a.pivot hi root (extraState t).reg
  nodes : ∀ d, ∃ j, Tagged owned (y.lane d) j
  archive : ArchiveState x root owned []
  size : t.size + 4 = s.size + 4*pkt.length

theorem Inside.unhook_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (arg 0) = .ptr (u p))
    (top : s.reg (arg 9) = .ptr root) (input : Supplied D f (s.reg (arg 1)) false pkt) :
    ∃ t y tab patch vs e owned, unhook.Runs s t (104*pkt.length+581) (s.size+4*pkt.length+1) ∧
      Unhooked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e owned := by
  obtain ⟨r,y,tab,patch,vs,e,run,prior⟩ := w.prepare_runs sp ptr top input
  obtain ⟨v,_,_,out⟩ := prior.2.2
  obtain ⟨_,_,live,_⟩ := out.graph
  obtain ⟨final,part,mask⟩ := out.packed
  have stock := out.archive mask
  obtain ⟨z,owned,go,snap,split,bl,_,_⟩ := disconnect_runs live.view stock (out.via mask) prior.2.1 part
  let t := RegisterMap.store extraPort r.reg z
  have call := RegisterMap.runs _ extraPort r.reg go
  unfold extraState at call
  rw [RegisterMap.store_gather] at call
  have eq : extraState t = z := RegisterMap.gather_store ..
  refine ⟨t,y,tab,patch,vs,e,owned,(Routine.seq_runs (arg 19) run call).mono
    (by omega) (max_le le_rfl run.output_size),
    ⟨r,final,prior,part,mask,bl,extra_preserves r z⟩,
    split,by rw [eq];exact snap,out.tagged mask prior.2.1 bl,stock_keep live.view bl stock,?_⟩
  have same : t.size = r.size := by
    change z.heap.keys.card = (frontBase r).heap.keys.card
    rw [split.size,part.size,bl.keys]
  rw [same]
  exact prior.1.properties.2.2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

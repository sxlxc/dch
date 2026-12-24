module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEntry
import Mathlib.Tactic

/-! Index the actual replacement and retain the old bridge inventory in the low bank. -/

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

def batch := Routine.seq (win 8) buildPacket (flood.bank spare)

theorem Inside.batch_runs {s : Store R_win 10} {base : Heap}
    (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g base)
    (ptr : s.reg (win 16) = .ptr a.pivot.addr)
    (input : Supplied D base (s.reg (win 30)) false pkt) :
    ∃ t, batch.Runs s t (104*pkt.length+54) (s.size+4*pkt.length+1) ∧
      Fresh D x lo a.pivot hi b pkt s.heap t := by
  obtain ⟨_,_,_,live,ov⟩ := inside.layout.physical
  obtain ⟨pre,tail,lane,_⟩ := inside.plan.current
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [lane])
  have lt : pre.length+1 < (x.lane b).length := by simp [lane]
  have atP : (x.lane b)[pre.length+1] = a.pivot := by simp [lane,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ lt
  rw [atP] at lk
  have rd := loc_read live ov mp (live.placed.loc _ (List.mem_toFinset.mpr mp) _ lk)
  have sub : SymbolicCreate.HeapSub base s.heap := by
    intro i row eq;rw [sp.eq];exact TieBookWrapper.rightRead sp.sep eq
  obtain ⟨y,first,idx,_⟩ := buildPacket_runs (s:=s) (a:=a)
    (sp.read (inside.packed.read rd)) (compress_other (by decide)) sub ptr input
  obtain ⟨t,last,_,_,result⟩ := floodBuilt_runs x lo hi (s:=y) (a:=a) idx
  rw [inside.plan.side] at result
  exact ⟨_,(Routine.seq_runs (win 8) first last).mono (by omega)
    (max_le le_rfl first.output_size),result⟩

def install := Routine.seq (main 19) (loadPatch.toRoutine (main 0))
  (RegisterMap.program batch scratch)

theorem Inside.install_runs {s : Full}
    (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) {w : Word}
    (picks : Picks (bank (core s)) x lo a.pivot hi w)
    (input : Supplied D f w false pkt) :
    ∃ t, install.Runs s t (104*pkt.length+65) (s.size+4*pkt.length+1) ∧
      (core t).reg = (core s).reg ∧ Fresh D x lo a.pivot hi b pkt s.heap (aux t) := by
  obtain ⟨y,load,eq,ports_⟩ := loadPatch_runs s
  have e : (aux y).heap = s.heap := ports_.heap
  obtain ⟨z,run,res⟩ := inside.batch_runs (s:=aux y) (e.symm ▸ sp)
    (ports_.pivot.trans picks.pivotPtr) ((ports_.packet.trans picks.packet).symm ▸ input)
  rw [e] at res
  have call := RegisterMap.runs _ scratch y.reg run
  unfold aux at call
  rw [RegisterMap.store_gather] at call
  refine ⟨_,(Routine.seq_runs (main 19) load call).mono (by omega)
    (max_le (by omega) (by rw [Store.size,e];rfl)),?_,?_⟩
  · rw [←eq]
    funext i
    exact RegisterMap.outside scratch y.reg z.reg (fun j => (ne_main i j).symm)
  unfold aux
  rw [RegisterMap.gather_store]
  exact res

def entry : Routine (140+R_win) 10 :=
  .seq (main 19) ((readCandidates.toRoutine 0).bank R_win) install

theorem Inside.entry_runs {s : Full}
    (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (main 2) = .ptr (u p))
    (input : Supplied D f (s.reg (main 1)) false pkt) :
    ∃ t, entry.Runs s t (104*pkt.length+98) (s.size+4*pkt.length+1) ∧
      (low (core t)).reg = (low (core s)).reg ∧
      Picks (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      Fresh D x lo a.pivot hi b pkt s.heap (aux t) := by
  obtain ⟨v,run,same,picks⟩ := inside.read (s:=core s) sp (inside.pointer.symm ▸ ptr)
  let extra := s.extra (R:=140) (K:=R_win)
  have first := (readCandidates.toRoutine 0).bank_runs extra run
  rw [show (core s).extend extra = s from Store.extend_base _] at first
  have e : (v.extend extra).heap = s.heap := by
    change (low v).heap = (low (core s)).heap
    rw [same]
  have pick : Picks (bank (core (v.extend extra))) x lo a.pivot hi (s.reg (main 1)) := by
    rw [show core (v.extend extra) = v from Store.base_extend ..];exact picks
  obtain ⟨t,last,keep,res⟩ := inside.install_runs (s:=v.extend extra) (e.symm ▸ sp) pick input
  rw [e] at res
  refine ⟨_,(Routine.seq_runs (main 19) first last).mono (by omega)
    (max_le (by change s.size ≤ _;omega) (by rw [Store.size,e];rfl)),?_,?_,res⟩
  · have reg : (low (core t)).reg = (low (core (v.extend extra))).reg := by
      funext i
      exact congrFun keep (Fin.castAdd 16 i)
    rw [reg,show core (v.extend extra) = v from Store.base_extend ..,same]
  have agree : SpineFront.bank (core t) = SpineFront.bank (core (v.extend extra)) :=
    funext fun i => congrFun keep (Fin.natAdd 124 i)
  rwa [agree]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

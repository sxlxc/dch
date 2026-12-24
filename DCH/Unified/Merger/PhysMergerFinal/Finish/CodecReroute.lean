module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPins
import Mathlib.Tactic

/-! Retire the four pivot cells, then splice the fresh packet into both linked lists. -/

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

theorem compressedEnds {w : InitLane.Wide}
    (ends : Ends w patch (vs.map Loc.addr) (vs.map Loc.node) e)
    (old : w.heap = patch ∪ outer)
    (new : Split (SpineFront.ports s).heap z base)
    (mask : Packed (fun i => i ∈ vs.map Loc.addr) patch z)
    (apart : ∀ u ∈ vs, ∀ v ∈ vs, u.node ≠ v.addr)
    (args : (SpineFront.ports s).reg = w.reg) :
    Ends (SpineFront.ports s) z (vs.map Loc.addr) (vs.map Loc.node) e := by
  generalize ns : vs.map Loc.node = nodes at ends ⊢
  generalize ls : vs.map Loc.addr = locs at ends ⊢
  cases ends with
  | empty top => exact .empty (by rw [args];exact top)
  | @segment locs nodes e ready mem a b c d =>
    obtain ⟨one,two,⟨_,lk,fst⟩,_,rd,last⟩ := ready
    rw [old,Finmap.lookup_union_left mem.2.2.1] at lk
    rw [old,Finmap.lookup_union_left mem.2.1] at rd
    have off : e.firstNode ∉ vs.map Loc.addr := by
      have node : e.firstNode ∈ vs.map Loc.node := by
        rw [ns];cases nodes with
        | nil => contradiction
        | cons n ns => exact List.mem_cons.mpr (.inl (Word.ptr.inj c).symm)
      obtain ⟨u,mu,eq⟩ := List.mem_map.mp node
      rintro hit
      obtain ⟨v,mv,ev⟩ := List.mem_map.mp hit
      exact apart _ mu _ mv (eq.trans ev.symm)
    exact .segment ⟨args ▸ one,args ▸ two,⟨_,new.read ((mask.keep off).trans lk),fst⟩,
      _,new.read (mask.read rd),(compress_other (by decide)).trans last⟩
      ⟨mask.mem.mpr mem.1,mask.mem.mpr mem.2.1,mask.mem.mpr mem.2.2.1,
      mask.mem.mpr mem.2.2.2⟩ a b c d

theorem splice_runs {w : Word}
    (picks : Picks (SpineFront.bank (core s)) x lo a.pivot hi w)
    (part : Split s.heap z (g ∪ f)) (dis : g.Disjoint f)
    (guards : Guards a idx g lo hi)
    (ends : Ends (mainBank {aux s with heap := patch ∪ outer})
      patch (vs.map Loc.addr) (vs.map Loc.node) e)
    (mask : Packed (fun i => i ∈ vs.map Loc.addr) patch z)
    (apart : ∀ u ∈ vs, ∀ v ∈ vs, u.node ≠ v.addr)
    (nil : (mainBank (aux s)).reg 8 = .nil) :
    ∃ t, splicePacket.Runs s t 44 s.size ∧
      Split t.heap (DisjointCoreWindow.linked (z ∪ stripped a idx g) (pins lo) (pins hi) e) f ∧
      t.size + 4 = s.size ∧ (∀ i : Fin 140, i.val < 2 ∨ 4 < i.val →
        (core t).reg i = (core s).reg i) := by
  obtain ⟨initial,zf⟩ := part.swap dis
  obtain ⟨v,one,out,size,keep⟩ := freePivot_runs (m:=core s) guards.cells initial picks.pivotPtr
  let extra := s.extra (R:=140) (K:=R_win)
  let m : Full := v.extend extra
  have go := (SpineFront.freePivot.toRoutine 0).bank_runs extra one
  rw [show (core s).extend extra = s from Store.extend_base _] at go
  have back : core m = v := Store.base_extend ..
  have same : SpineFront.bank (core m) = SpineFront.bank (core s) := by
    rw [back]
    funext i
    exact keep (Fin.natAdd 124 i) (.inr (by simp;omega))
  obtain ⟨frame,sep⟩ := out.swap zf
  have total : Split m.heap (z ∪ stripped a idx g) f :=
    ⟨frame.eq.trans Finmap.union_assoc.symm,rows_disjoint_union_left.mpr ⟨zf,sep⟩⟩
  have args : (SpineFront.ports m).reg = (mainBank (aux s)).reg := by
    funext i
    change m.reg (linkPort i) = _
    have eq (j : Fin R_win) : m.reg (scratch j) = s.reg (scratch j) := by
      have at_ (u : Full) : u.reg (scratch j) = u.reg (Fin.natAdd 140 j) := rfl
      rw [at_,at_ s]
      simp [m,Store.extend,extra,Store.extra]
    exact eq (win (Fin.castAdd 89 i))
  have physical := compressedEnds (s:=m) ends (outer:=outer) rfl frame mask apart args
  have add {p : DisjointCoreWindow.Pair} (ok : p.live (stripped a idx g)) :
      p.live (z ∪ stripped a idx g) :=
    ⟨Finmap.mem_union.mpr (.inr ok.1),Finmap.mem_union.mpr (.inr ok.2)⟩
  obtain ⟨_,lk,ln⟩ := guards.fields lo (by simp)
  obtain ⟨_,rk,rn⟩ := guards.fields hi (by simp)
  have dg := (rows_disjoint_union_right.mp frame.sep).1
  obtain ⟨t,two,result,reg⟩ := wirePins (s:=m) (same.symm ▸ picks) total
    (fun _ m => Finmap.mem_union.mpr (.inl m)) (TieBookWrapper.rightRead dg lk) ln
    (TieBookWrapper.rightRead dg rk) rn (add guards.left) (add guards.right) physical
    ((congrFun args 8).trans nil)
  refine ⟨t,(Routine.seq_runs (main 19) go two).mono le_rfl (max_le le_rfl one.output_size),result,?_,?_⟩
  · rw [Store.size,result.size,linked_keys,←total.size]
    exact size
  rw [reg,back]
  exact keep

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

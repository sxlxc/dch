module
public import DCH.Unified.Merger.DisjointCore.Pricing
public import DCH.Unified.Merger.DisjointCore.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Split Returned volume values visibleSize)
variable {d : Directory} {I : Inputs} {u : Point → ℕ} {x : Data} {s : Store R_core 10}
  {h f : Heap}

def finishCoreRoutine : Routine R_core 10 := (publishCore.bank 19).bank spare

def small (s : Store R_core 10) : Mem := (s.base (R:=35) (K:=spare)).base (R:=16) (K:=19)

theorem headroom (part : Split s.heap h f) (body : Assembled x h) (logical : Logical x I ∅ u)
    (bases : Bases d I x h) (dir : DirStored10 d f I.points) :
    s.size + 1 + I.visible.length ≤ C_core*volume I + f.keys.card := by
  let i := s.heap.keys.sup Nat.succ
  obtain ⟨fr,nf⟩ := part.fresh (i:=i) (fresh_notMem_heap _)
  have live : Bases d I x (h.insert i (headerRow x)) := by
    refine ⟨?_,bases.inj,bases.realBase⟩
    intro p m
    obtain ⟨_,lk,_⟩ := dir.1 p m
    exact fun bad => (part.insert nf (headerRow x)).sep _ (Finmap.mem_keys.mp bad)
      (Finmap.mem_of_lookup_eq_some lk)
  have rep : DraftRep d i I ∅ u (charge I x) (h.insert i (headerRow x)) :=
    ⟨x,body.mount fr,logical,live,rfl⟩
  have room := rep.room
  rw [keys_insert_card_of_notMem _ (by simpa only [Finmap.mem_keys] using fr)] at room
  have v : I.visible.length ≤ volume I := (visibleSize I).trans (by unfold volume;omega)
  rw [Store.size,part.size]
  omega

theorem finishCore_runs (part : Split s.heap h f) (body : Assembled x h)
    (heads : Heads (small s) x) (logical : Logical x I ∅ u) (bases : Bases d I x h)
    (dir : DirStored10 d f I.points) (trees : InitialTrees x) :
    ∃ t r g w, finishCoreRoutine.Runs s t w (C_core*volume I+f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ Published d I u x r g ∧
      Returned (values d I ∅ u) t.heap g f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w + charge I x ≤ C_core*volume I := by
  obtain ⟨t,r,g,go,cur,rep,report⟩ := publishCore_runs (s:=small s) part body heads logical bases dir
  let v := s.base (R:=35) (K:=spare)
  let a := v.extra (R:=16) (K:=19)
  let b := s.extra (R:=35) (K:=spare)
  have run := publishCore.bank_runs a go
  change (publishCore.bank 19).Runs ((v.base (R:=16) (K:=19)).extend v.extra) _ _ _ at run
  rw [Store.extend_base] at run
  have call := (publishCore.bank 19).bank_runs b run
  have eq : v.extend b = s := Store.extend_base s
  rw [eq] at call
  have reg (j : Fin 16) : ((t.extend a).extend b).reg (Fin.castAdd spare (Fin.castAdd 19 j)) =
      t.reg j := by simp [Store.extend]
  have cheap : 32*I.visible.length+43 ≤ 2048*initUnit*volume I := by
    have pos : 1 ≤ initUnit := by rw [initUnit];omega
    have cap := Nat.mul_le_mul_right (volume I) (Nat.mul_le_mul_left 2048 pos)
    apply le_trans _ cap
    have := visibleSize I
    unfold volume
    omega
  refine ⟨_,r,g,_,call.mono le_rfl (headroom part body logical bases dir),
    (reg 9).trans cur,rep,?_,initial_price logical trees cheap⟩
  change Returned _ t.heap _ _ (((t.extend a).extend b).reg
    (Fin.castAdd spare (Fin.castAdd 19 (0 : Fin 16)))) _
  rw [reg];exact report

end DCH.Unified.Merger.DisjointCore

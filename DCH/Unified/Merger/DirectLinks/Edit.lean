module

public import DCH.Unified.Merger.DirectLinks.Stage
public import DCH.Unified.Merger.DirectLinks.Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared

variable {side : Bool} {h g f : Rows 10} {root pub base : ℕ} {xs ys : List Site}
    {s : State} {a : Site} {ls rs ads : List ℕ} {pkt : Word} {shared : Prop}
    {d : Directory} {I : Inputs} {L : List Point}

def Edited (d : Directory) (side : Bool) (L : List Point) (h f : Rows 10)
    (root pub : ℕ) (xs ys : List Site) (a : Site) (shared : Prop) (t : Mem) (tExtra : Fin 64 → Word) :=
  ∃ c g fresh cells, Retired h g root pub side xs ys a (d.base a.point) shared c tExtra ∧
    c.Stored g ∧ g.keys = h.keys ∧ Result d side L c g f fresh cells t ∧
    (fresh ∪ c.after g cells).keys.card + 2 = h.keys.card + 2*L.length

theorem splice_runs {u : Mem} {ex : Fin 64 → Word}
    (armed : Armed h root side xs ys a (d.base a.point) pub pkt shared u ex)
    (heap : u.heap = h ∪ f) (dis : h.Disjoint f)
    (stored : DirStored10 d f (I.points ∪ L.toFinset)) (packet : Packet10 d f pkt L ads) :
    ∃ t, (spliceCode side).Runs u t (46*L.length+61) (u.size+2*L.length) ∧
      t.reg 9 = u.reg 9 ∧ Edited d side L h f root pub xs ys a shared t ex := by
  have inc : ∀ p ∈ L, p ∈ I.points ∪ L.toFinset :=
    fun _ m => Finset.mem_union_right _ (List.mem_toFinset.mpr m)
  unfold spliceCode
  cases armed with
  | @single c x addr absent ports nil empty =>
    obtain ⟨t,k,cs,go,top,res⟩ := Splice.routine_runs side x.stored heap dis stored inc
      (ports.packet.symm ▸ packet) (ports.publicPtr.trans (by rw [x.addr,addr])) ports.parent
    rw [x.field] at go
    refine ⟨t,?_,top,c,h,k,cs,.inl ⟨absent,rfl,x,addr,empty⟩,x.stored,rfl,res,res.size x.stored⟩
    exact (ifEq_true (nil.trans ports.clear.symm) (branch_runs (side:=side)
      (next:=Splice.routine side) ports.parent ports.core go)).mono (by omega) (by omega)
  | @dual b c e x y pair present ports other twin pr node owner =>
    obtain ⟨v,z,j,go,ready,parent,hv,ptr,pack,save,par⟩ := prepare_parent pair heap other ports.publicPtr
    have sep : j.Disjoint f := fun i m =>
      dis i (Finmap.mem_keys.mp (ready.keys ▸ Finmap.mem_keys.mpr m))
    obtain ⟨t,k,cs,run,top,res⟩ := Splice.routine_runs side ready.stored hv sep stored inc
      (by rw [pack,ports.packet];exact packet) ptr par
    rw [ready.field] at run
    have both := Routine.seq_runs 8 go run
    rw [x.field,y.field] at both
    have rhs := branch_runs (side:=!side) (next:=fun j =>
      .seq 8 (prepare (slot side root c.parent) j) (Splice.routine side (slot side root c.parent)))
      other.right ports.core both
    have lhs := branch_runs (side:=side) (next:=fun i =>
      branch (!side) 12 (fun j => .seq 8 (prepare i j) (Splice.routine side i)))
      ports.parent ports.core rhs
    have size := go.output_size
    refine ⟨t,?_,top.trans save,z,j,k,cs,.inr ⟨present,b,c,e,x,y,pair,ready,parent,twin,pr,node,owner⟩,
      ready.stored,ready.keys,res,by rw [← ready.keys];exact res.size ready.stored⟩
    exact (ifEq_false (by simp [other.y,ports.clear]) lhs).mono (by omega) (by omega)

theorem source_runs (w : Window h pub root pkt a ls rs s)
    (pick : Choice g root side xs ys a (d.base a.point) pub (fieldAt h a.addr 4) shared)
    (same : g.lookup a.addr = h.lookup a.addr) (heap : s.heap = g ∪ f) (dis : g.Disjoint f)
    (stored : DirStored10 d f (I.points ∪ L.toFinset)) (packet : Packet10 d f pkt L ads) :
    ∃ t : State, (sourceCode side).Runs s t (46*L.length+92) (s.size+2*L.length) ∧
      t.reg 9 = s.reg 9 ∧ Window h pub root pkt a ls rs t ∧
      Edited d side L g f root pub xs ys a shared (t.base (R:=16) (K:=64)) (t.extra (R:=16) (K:=64)) := by
  obtain ⟨u,go,hu,save,win,ready⟩ := stage_runs w pick same heap
  obtain ⟨v,run,root',res⟩ := splice_runs ready (hu.trans heap) dis stored packet
  have lift := (spliceCode side).bank_runs (u.extra (R:=16) (K:=64)) run
  rw [Store.extend_base] at lift
  have sz : (u.base (R:=16) (K:=64)).size ≤ s.size := go.output_size
  refine ⟨_,(Routine.seq_runs 8 go lift).mono (by omega) (by omega),?_,win.bank v,?_⟩
  · have eq (i : Fin 16) : (v.extend (u.extra (R:=16) (K:=64))).reg (Fin.castAdd 64 i) = v.reg i := by
      simp [Store.extend]
    exact (eq 9).trans (root'.trans save)
  have eq : (v.extend (u.extra (R:=16) (K:=64))).extra (R:=16) (K:=64) =
      u.extra (R:=16) (K:=64) := by funext i; simp [Store.extra,Store.extend]
  rw [Store.base_extend,eq]
  exact res

end DCH.Unified.Merger.DirectLinks

module

public import DCH.Merger.Machine.ScanPivotNativeScan
import Mathlib.Tactic

/-! Clone a public fork packet into source shells while preserving the handle, directory, point data, and complete caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}

def beginCopy (m : Memory) (x : Cell) (xs : List Cell) : Memory :=
  ⟨Function.update (Function.update (Function.update (Function.update m.regs 6 (.ptr x.base))
    1 (head xs)) 4 (.ptr m.fresh)) 2 (.ptr m.fresh),m.heap.insert m.fresh (row x.base)⟩

theorem clone_runs (s : Local) (xs : List Cell) (present : Chain s.heap 1 xs) (hd : s.reg 1=head xs) :
    ∃ (t : Local) (ys : List Cell),clone.Runs s t (8*xs.length+4) (s.size+xs.length) ∧
      Copy s.heap t.heap xs ys ∧ t.reg 0=s.reg 0 ∧ t.reg 1=head ys ∧ t.reg 9=s.reg 9 := by
  let m : Memory := ⟨s.reg,s.heap⟩
  let a := m.set 3 .nil
  cases xs with
  | nil =>
    have run := block blocks (b:=0) (dst:=5) (m:=m) (n:=a) rfl
      (by simp [blocks,a,m,Memory.set,Jump.target,Function.update,hd,head])
    refine ⟨⟨a.regs,a.heap⟩,[],⟨entry blocks 5,halt blocks (b:=5) rfl rfl a,run.weaken ?_ ?_⟩,
      ⟨.nil,trivial,rfl,rfl,by simp⟩,rfl,hd,rfl⟩
    · decide
    · simp [blocks,Op.allocations,m,Store.size]
  | cons x xs =>
    let b := beginCopy a x xs
    have init := block blocks (b:=0) (dst:=1) (m:=m) (n:=a) rfl
      (by simp [blocks,a,m,Memory.set,Jump.target,Function.update,hd,head])
    have hd' : a.regs 1=.ptr x.addr := hd
    have step := block blocks (b:=1) (dst:=2) (m:=a) (n:=b) (by
      obtain ⟨r,lk,base,link,_,_⟩ := present
      change a.heap.lookup x.addr=some r at lk
      simp [blocks,runOps,Op.apply,change,hd',lk,base,link,Function.update,b,beginCopy,row,
        Finmap.insert_insert,Memory.fresh]) rfl
    have first : Trace (machine blocks) (At 0 m) (At 2 b) 8 (s.size+1) := by
      simpa [blocks,Op.allocations,m,a,Memory.set,Store.size] using init.then_ step
    obtain ⟨u,ys,go,copy,saved,ret,root⟩ := scan xs s.heap b x a.fresh present.tail
      (SourceSplice.Chain.hasPayload present List.mem_cons_self).2 a.fresh_absent rfl
      (by simp [b,beginCopy,Function.update]) rfl rfl
    let t := u.set 1 (.ptr a.fresh)
    have finish := block blocks (b:=4) (dst:=5) (m:=u) (n:=t)
      (by simp [blocks,runOps,Op.apply,ret,b,beginCopy,t,Memory.set]) rfl
    have size : b.heap.keys.card=s.size+1 := by
      change (a.heap.insert a.fresh _).keys.card=a.heap.keys.card+1
      rw [insertKeys,Finset.card_insert_of_notMem a.fresh_absent]
    refine ⟨⟨t.regs,t.heap⟩,replica a.fresh x::ys,
      ⟨entry blocks 5,halt blocks (b:=5) rfl rfl t,((first.then_ go).then_ finish).weaken ?_ ?_⟩,
      copy,saved.trans rfl,rfl,root.trans rfl⟩
    · simp [blocks];omega
    · simp [blocks,size,copy.room,Store.size,Op.allocations];omega

variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local}

theorem receive (ready : Ready m I dir l r A B es) (same : s.heap=m.heap)
    (arg : s.reg 0=.ptr (locate es p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (d : Bool) :
    ∃ (t : Local) (ys : List Cell),clone.Runs s t (8*L.length+4) (s.size+L.length) ∧
      Native.OpenInput m ⟨t.reg,t.heap⟩ ys (ys.map (fun z => (z.point,z.base))) I dir l r A B es d p L ∧
      (∀c∈ys,c.base=D.base c.point) ∧ (∀c∈ys,FingerTree.Code.read t.heap c.addr 5=some .nil) ∧
      t.size=s.size+L.length := by
  obtain ⟨xs,hd,chain,points,owned⟩ := packet.contents
  subst L
  obtain ⟨t,ys,run,copy,kept,head_,held⟩ := clone_runs s xs chain hd
  have base : ys.map Cell.base=ys.map (D.base ∘ Cell.point) := by
    rw [copy.bases,←List.map_map,copy.points,List.map_map]
    exact List.map_eq_map_iff.mpr owned
  rw [List.length_map]
  exact ⟨t,ys,run,⟨ready,copy.points,rfl,copy.chain,same ▸ copy.extends_,fun i hi => by
    rw [←same]
    exact new_cells copy.fresh _ (List.mem_reverse.mpr hi),kept.trans arg,head_,held.trans root⟩,
    List.map_eq_map_iff.mp base,copy.blank,copy.room⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Parametric.NavigationTraversal
import Mathlib.Tactic

/-! Publish an update directory and its two historical extrema in a
resident extent sidecar. The low-key cutoff points back to the
sidecar, as required by the multilevel hierarchy search. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationSidecar
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationBuildMachine (Wrapped wrapRow emit states rowOf emit_runs)
open PageEditMachine (Kept)
open PageKeyMachine (CutAt KeyAt)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4

structure At {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4) (store : RecordKeys.Store α)
    (side lo hi : ℕ) : Prop where
  get : ∃ nav d key, h.lookup side=some (row (.ptr nav) (.scalar (store.arity:ℝ)) (.ptr lo) (.ptr hi)) ∧
    PageSeekMachine.Stored addr slot fb tag h store.dir nav d key ∧
    CutAt h fb lo (.key store.dir.low) ∧ CutAt h fb hi (.key store.dir.high) ∧
    HierarchySeekMachine.Held h lo 3 (.ptr side) ∧
    (∀z∈store.dir.low.origin,z.Valid tag) ∧ ∀z∈store.dir.high.origin,z.Valid tag

theorem At.mono {α : Type} {addr slot : α→ℕ} {fb tag h k store a l r} (v : At addr slot fb tag h store a l r)
    (keep : Kept h k) : At addr slot fb tag k store a l r := by
  obtain ⟨i,d,w,read,tree,lo,hi,aux,vl,vh⟩ := v.get
  exact ⟨i,d,w,keep _ _ read,tree.mono keep,lo.mono keep,hi.mono keep,aux.mono keep,vl,vh⟩

/-- The new low cutoff is itself the entry point for the next update
descent. Child update directories remain the stored continuations. -/
theorem At.hierarchy {addr slots : HierarchySeekMachine.Handles} {fb tag h k} {t : RecordKeys.Tree (k+1)}
    {a l r} (v : At (addr k) (slots k) fb tag h t.2 a l r) (own : slots (k+1) t=l)
    {next : RecordKeys.Item (RecordKeys.Tree k)→Word}
    (children : ∀e∈PageCollectMachine.items t.2.dir, HierarchySeekMachine.Stored addr slots fb tag h k e.data (next e)) :
    HierarchySeekMachine.Stored addr slots fb tag h (k+1) t (.ptr a) := by
  obtain ⟨_,_,_,rd,tree,_,_,aux,_,_⟩ := v.get
  exact .node (own ▸ aux) rd tree children

def prepare : Code := ops [.read 0 1 20,.read 0 2 18,.read 0 3 19,.assignment (.constant 0 3),
  .assignment (.copy 19 4),.assignment (.copy 19 5),.assignment (.clear 6)]
def parentArgs : Code := ops [.assignment (.copy 11 21),.assignment (.copy 20 3),.assignment (.copy 23 4),
  .assignment (.clear 5),.assignment (.copy 11 6)]
def lowArgs : Code := ops [.assignment (.copy 11 22),.assignment (.constant 0 3),.assignment (.copy 18 4),
  .assignment (.copy 18 5),.assignment (.copy 11 6)]
def finish : Code := ops [.write 22 2 11,.assignment (.copy 11 0)]
def program : Routine 32 4 := .seq 0 (prepare.code 0) (.seq 0 emit (.seq 0 (parentArgs.code 0)
  (.seq 0 emit (.seq 0 (lowArgs.code 0) (.seq 0 emit (finish.code 0))))))

private theorem fresh_absent (h : Heap 4) : QueryPageMachine.fresh h∉h.keys :=
  fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)

private theorem keep_key {h k fb i x} (v : KeyAt h fb i x) (keep : Kept h k) : KeyAt k fb i x := by
  obtain ⟨l,r,key,⟨a,al,av⟩,⟨b,bl,bv⟩⟩ := v;exact ⟨l,r,keep _ _ key,⟨a,keep _ _ al,av⟩,⟨b,keep _ _ bl,bv⟩⟩

theorem make_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (store : RecordKeys.Store α) {fb tag wrap}
    (built : Wrapped addr slot fb tag s.heap store.dir wrap) (input : s.reg 0=.ptr wrap) (arity : s.reg 23=.scalar (store.arity:ℝ)) :
    ∃ u side lo hi,program.Runs s u 80 (s.size+3) ∧ u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧
      At addr slot fb tag u.heap store side lo hi ∧ Kept s.heap u.heap ∧ u.size=s.size+3 := by
  obtain ⟨d,nav,l,r,key,rd,tree,kl,kr,vl,vr⟩ := built.get
  let a := ((((((s.put 20 (.ptr nav)).put 18 (.ptr l)).put 19 (.ptr r)).put 3 (.scalar 0)).put 4 (.ptr r)).put 5 (.ptr r)).put 6 .nil
  have ev : prepare.exec s=some a := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,a,input,rd,wrapRow,row]
  let hi := QueryPageMachine.fresh s.heap
  let b := states a
  obtain ⟨mkHigh,highRead,k₁,z₁⟩ := emit_runs a
  let c := ((((b.put 21 (.ptr hi)).put 3 (.ptr nav)).put 4 (.scalar (store.arity:ℝ))).put 5 .nil).put 6 (.ptr hi)
  have pc : parentArgs.exec b=some c := by simp [parentArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,c,
    show b.reg 11=.ptr hi from rfl,show b.reg 20=.ptr nav from rfl,show b.reg 23=.scalar (store.arity:ℝ) from arity]
  let side := QueryPageMachine.fresh b.heap
  let m := states c
  obtain ⟨mkSide,sideRead,k₂,z₂⟩ := emit_runs c
  let v := ((((m.put 22 (.ptr side)).put 3 (.scalar 0)).put 4 (.ptr l)).put 5 (.ptr l)).put 6 (.ptr side)
  have lx : lowArgs.exec m=some v := by simp [lowArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,v,
    show m.reg 11=.ptr side from rfl,show m.reg 18=.ptr l from rfl]
  let lo := QueryPageMachine.fresh m.heap
  let q := states v
  obtain ⟨mkLow,lowRead,k₃,z₃⟩ := emit_runs v
  let hdr := row (.ptr nav) (.scalar (store.arity:ℝ)) (.ptr lo) (.ptr hi)
  let u : Mem := ⟨Function.update q.reg 0 (.ptr lo),q.heap.insert side hdr⟩
  have old : q.heap.lookup side=some (row (.ptr nav) (.scalar (store.arity:ℝ)) .nil (.ptr hi)) := k₃ _ _ sideRead
  have installed : Function.update (row (.ptr nav) (.scalar (store.arity:ℝ)) .nil (.ptr hi)) 2 (.ptr lo)=hdr := by
    funext j;fin_cases j <;> rfl
  have publish : finish.exec q=some u := by
    simp [finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,show q.reg 22=.ptr side from rfl,
      show q.reg 11=.ptr lo from rfl,old,installed]
  have earlier : Kept b.heap u.heap := by
    intro i record read
    have ne : i≠side := fun eq => fresh_absent _ (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (Finmap.lookup_insert_of_ne _ ne).trans (k₃ _ _ (k₂ _ _ read))
  have keep : Kept s.heap u.heap := fun i record read => earlier _ _ (k₁ i record read)
  have prior : side∈m.heap.keys := Finmap.mem_of_lookup_eq_some sideRead
  have apart : lo≠side := fun eq => (show lo∉m.heap.keys from fresh_absent _) (eq ▸ prior)
  have raw : u.heap.lookup lo=some (row (.scalar 0) (.ptr l) (.ptr l) (.ptr side)) :=
    (Finmap.lookup_insert_of_ne _ apart).trans lowRead
  have low : CutAt u.heap fb lo (.key store.dir.low) := ⟨l,l,_,by simpa [Physical.Entry.cutTag] using raw,keep_key kl keep,keep_key kl keep⟩
  have high_ : u.heap.lookup hi=some (row (.scalar 0) (.ptr r) (.ptr r) .nil) := earlier _ _ highRead
  have high : CutAt u.heap fb hi (.key store.dir.high) := ⟨r,r,_,by simpa [Physical.Entry.cutTag] using high_,keep_key kr keep,keep_key kr keep⟩
  obtain ⟨end_,us⟩ := finish.sound 0 publish
  have full := Routine.seq_runs 0 (prepare.sound 0 ev).1 (Routine.seq_runs 0 mkHigh (Routine.seq_runs 0 (parentArgs.sound 0 pc).1
    (Routine.seq_runs 0 mkSide (Routine.seq_runs 0 (lowArgs.sound 0 lx).1 (Routine.seq_runs 0 mkLow end_)))))
  have bs : b.size=s.size+1 := z₁
  have ms : m.size=b.size+1 := z₂
  have qs : q.size=m.size+1 := z₃
  exact ⟨u,side,lo,hi,full.mono (by decide)
    (by change max s.size (max (s.size+1) (max b.size (max (b.size+1) (max m.size (max (m.size+1) q.size)))))≤_;omega),
    rfl,rfl,rfl,⟨nav,d,key,Finmap.lookup_insert _,tree.mono keep,low,high,⟨_,raw,rfl⟩,vl,vr⟩,keep,by omega⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationSidecar

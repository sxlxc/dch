module
public import DCH.Unified.Merger.DisjointCoreCreate.RayFire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
open DCH.Unified.Merger.MergerInit.Sweep (left right single At)

def paired : Step 16 10 := .seq (single 0) (.seq (pair left 5 6) (pair right 7 8))

variable {C : Caches} {base f h : Rows 10} {s : Mem} {l r : Slider}
    {ms : List Marker} {p : TaggedPoint} {prev next : Option TaggedPoint}

theorem stored {d : Bool} {q : Option TaggedPoint} {c : Slider}
    (ne : (shoot d p q c).1 ≠ .point p) :
    (shoot d p q c).1 = answer (if d then q.getD p else p)
      (if d then p else q.getD p) (shoot d p q c).2 := by
  cases q
  · exact (ne rfl).elim
  rfl

theorem paired_runs (src : Source C base f) (data : Data C f h s ms)
    (pt : point f (s.reg 0) p) (nil : s.reg 15 = .nil)
    (a : At base left s (shoot false p next l).2)
    (b : At base right s (shoot true p prev r).2) (nl : l.all ≠ []) (nr : r.all ≠ []) :
    ∃ u g, Run (lift (paired.toRoutine 15)) s u 50 (s.size+1) ∧
      Emitted C f h s ms (.point p) g u ∧
      Saved C g (u.reg 9) ⟨.point p,(shoot false p next l).1,(shoot true p prev r).1⟩ := by
  let i := s.heap.keys.sup Nat.succ
  let v := Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 9
    (s.reg 9)) 1 (s.reg 0)) 0 (.scalar 0)
  let u : Mem := ⟨(((s.put 13 (.ptr i)).put 9 (.scalar 0)).put 9 (.ptr i)).reg,s.heap.insert i v⟩
  have ev : (single 0).exec s = some u := by
    simp +decide [single,Step.seqList,Step.exec,u,v,i,Store.put]
  have fresh : i ∉ s.heap := fresh_notMem_heap _
  have old : HeapSub f s.heap := fun _ _ l => data.inc _ _ (data.base _ _ l)
  have new : i ∉ f := fun m => by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (old _ _ lk))
  have inc (w : Row) : HeapSub f (s.heap.insert i w) :=
    fun _ _ lk => Selection.grow fresh _ _ (old _ _ lk)
  let x := answer p (next.getD p) (shoot false p next l).2
  let y := answer (prev.getD p) p (shoot true p prev r).2
  have pos : At base left u (shoot false p next l).2 := by
    constructor
    · exact a.prev
    exact a.cur
  obtain ⟨m,one⟩ := pair_exec (s:=u) (i:=i) (r:=v) (j:=5) (k:=6) src pos nil rfl
    (Finmap.lookup_insert _) (inc _) new (by rw [shoot_all];exact nl) rfl (by decide) p (next.getD p)
  let v₁ := paint v 5 6 (First C x) (Second C x)
  let w : Mem := ⟨(u.put 13 m).reg,s.heap.insert i v₁⟩
  rw [show u.heap = s.heap.insert i v from rfl,Finmap.insert_insert] at one
  have mid : At base right w (shoot true p prev r).2 := ⟨b.prev,b.cur⟩
  obtain ⟨n,two⟩ := pair_exec (s:=w) (i:=i) (r:=v₁) (j:=7) (k:=8) src mid nil rfl
    (Finmap.lookup_insert _) (inc _) new (by rw [shoot_all];exact nr) rfl (by decide) (prev.getD p) p
  let v₂ := paint v₁ 7 8 (First C y) (Second C y)
  let t : Mem := ⟨(w.put 13 n).reg,s.heap.insert i v₂⟩
  rw [show w.heap = s.heap.insert i v₁ from rfl,Finmap.insert_insert] at two
  change (pair left 5 6).exec u = some w at one
  change (pair right 7 8).exec w = some t at two
  have exec : paired.exec s = some t := by
    rw [paired,Step.exec,ev,Option.bind_some,Step.exec,one,Option.bind_some,two]
  obtain ⟨out,sub⟩ := data.alloc (u:=t) (r:=v₂) fresh rfl rfl rfl rfl
  obtain ⟨j,e,tag⟩ := pt
  refine ⟨t,_,bank ((Step.sound _ _ exec).1.mono (by decide) (by exact le_rfl)),
    ⟨out,sub,⟨i,rfl,v₂,j,Finmap.lookup_insert _,rfl,e,tag_mono tag out.base⟩,?_⟩,
    i,v₂,rfl,Finmap.lookup_insert _,?_,?_⟩
  · intro j x y;simp [t,w,u,Store.put,x,y]
  · change (shoot false p next l).1 ≠ .point p → _
    intro ne
    change _ = First C (shoot false p next l).1 ∧ _ = Second C (shoot false p next l).1
    rw [stored ne];exact ⟨rfl,rfl⟩
  change (shoot true p prev r).1 ≠ .point p → _
  intro ne
  change _ = First C (shoot true p prev r).1 ∧ _ = Second C (shoot true p prev r).1
  rw [stored ne];exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.MergerInit.Retain

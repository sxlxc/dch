module

public import DCH.Hull.ChartSlotPlain
import Mathlib.Tactic

/-! Three translated instructions reserve a fresh row and link it
to the private allocation list. They do not touch the other arena. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {m k frame : Rows 6} {s : Host R} {d : Index R}

theorem add_link {w : Word} {a : ℕ} (rel : Release m w) (fresh : a∉m) :
    Release (m.insert a (blank w)) (.ptr a) := by
  obtain ⟨xs,spine,nd,cover,start⟩ := rel
  have miss : a∉xs := fun hit => fresh (show a∈m.keys from cover ▸ List.mem_toFinset.mpr hit)
  refine ⟨a::xs,⟨⟨_,Finmap.lookup_insert _,start⟩,?_⟩,List.nodup_cons.mpr ⟨miss,nd⟩,?_,rfl⟩
  · clear cover start nd
    induction xs with
    | nil => trivial
    | cons i xs ih =>
      obtain ⟨⟨r,rd,link⟩,rest⟩ := spine
      have diff : i≠a := fun e => miss (e ▸ List.mem_cons_self)
      exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ diff).trans rd,link⟩,
        ih rest (fun h => miss (.tail _ h))⟩
  · rw [List.toFinset_cons,cover];ext;simp [Finmap.mem_keys]

theorem keys_insert {F : ℕ} (m : Rows F) (i : ℕ) (r : Fin F → Word) :
    (m.insert i r).keys=insert i m.keys := by ext;simp [Finmap.mem_keys]

theorem push {i j l n : PC P} (first : (program P).code i=.alloc d j)
    (second : (program P).code j=.write d 5 head l)
    (third : (program P).code l=.copy d head n)
    (ne : d≠head) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (release : Release m (s.reg head)) :
    ∃t k a,Trace (program P).machine ((program P).state i s) ((program P).state n t)
       3 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (t.reg head) ∧
      a∉m ∧ k=m.insert a (blank (s.reg head)) ∧ t.reg d=.ptr a ∧ t.size=s.size+1 ∧
      ∀r,r≠d → r≠head → t.reg r=s.reg r := by
  let a := s.heap.keys.sup Nat.succ
  let k := m.insert a (blank (s.reg head))
  let u : Host R := ⟨Function.update s.reg d (.ptr a),s.heap.insert a (fun _ => .nil)⟩
  let v : Host R := ⟨u.reg,k ∪ frame⟩
  let t := v.put head (.ptr a)
  have fresh : a∉s.heap := fun hit => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hit)
  have sep := fresh
  rw [eq,Finmap.mem_union,not_or] at sep
  have one_ : Step P i j s u := by
    simp [Step,Routine.state,Routine.machine,PointerMachine.step,first,State.fresh,u,a]
  have two_ : Step P j l u v := by
    simp [Step,Routine.state,Routine.machine,PointerMachine.step,second,u,v,k,eq,
      Function.update_of_ne ne.symm,blank,Finmap.insert_union]
  have three_ : Step P l n v t := by
    simp [Step,Routine.state,Routine.machine,PointerMachine.step,third,v,u,t,Store.put]
  have ks : (k ∪ frame).keys=insert a s.heap.keys := by
    rw [eq];ext;simp [k,Finmap.mem_keys,or_assoc]
  have sz : v.size=s.size+1 := by
    change (k ∪ frame).keys.card=s.heap.keys.card+1
    rw [ks,Finset.card_insert_of_notMem fresh]
  have su : u.size=s.size+1 := by
    simp [u,Store.size,keys_insert,Finset.card_insert_of_notMem (show a∉s.heap.keys from fresh)]
  refine ⟨t,k,a,(Trace.step one_ (Trace.step two_ (Trace.step three_ (.refl _)))).weaken
    le_rfl ?_,rfl,?_,by simpa [t,Store.put] using add_link release sep.1,sep.1,rfl,?_,sz,?_⟩
  · change max s.size (max u.size (max v.size v.size))≤_;omega
  · intro b hb
    rcases Finmap.mem_insert.mp hb with rfl|h
    · exact sep.2
    · exact dis _ h
  · simp [t,v,u,Store.put,Function.update_of_ne ne]
  · intro r nr token
    simp [t,v,u,Store.put,Function.update_of_ne nr,Function.update_of_ne token]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

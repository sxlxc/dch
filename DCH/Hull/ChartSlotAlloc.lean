module

public import DCH.Hull.ChartSlotPush
import Mathlib.Tactic

/-! Seven physical instructions allocate one native record. Both fresh
rows are registered on the release spine and the new header points
to its upper row. The address returned to the program is the lower row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {s : Host R} {x : Fin R → Word} {i j : Fin P.labels} {d : Fin R}

theorem allocate (ok : View H x s m frame mate) (op : P.code i=.alloc d j) :
    ∃t k a next,Run P i j s t 7 (s.size+2) ∧
      View (H.insert a (fun _ => .nil)) (Function.update x d (.ptr a)) t k frame next ∧
      a∉H ∧ k.keys.card=m.keys.card+2 ∧ m.keys⊆k.keys ∧
      Kept H m mate (H.insert a (fun _ => .nil)) k next := by
  have code (r : Fin 7) : (program P).code (pc P i r)=alloc P i d j r := by
    rw [at_pc,instr,op]
  obtain ⟨u,w,a,go,heap,dis,rel,fresh,wa,low,su,keep⟩ :=
    push (j:=pc P i 1) (l:=pc P i 2) (n:=pc P i 3)
      (code 0) (code 1) (code 2) (head_ne d) ok.union ok.disjoint ok.release
  obtain ⟨v,z,b,more,heap',away,done_,unused,zb,hi,sv,held⟩ :=
    push (d:=tmp) (j:=pc P i 4) (l:=pc P i 5) (n:=pc P i 6)
      (code 3) (code 4) (code 5) (by intro eq;have h := congrArg Fin.val eq;change R=R+1 at h;omega) heap dis rel
  have exists_ : a∈w := by rw [wa];simp
  have diff : b≠a := fun eq => unused (eq.symm ▸ exists_)
  have newB : b∉m := by rw [wa,Finmap.mem_insert,not_or] at unused;exact unused.2
  have lo : v.reg (reg d)=.ptr a := (held _ (apart _) (head_ne _)).trans low
  have atA : z.lookup a=some (blank (s.reg head)) := by
    rw [zb,wa,Finmap.lookup_insert_of_ne _ diff.symm,Finmap.lookup_insert]
  have atB : z.lookup b=some (blank (u.reg head)) := by rw [zb,Finmap.lookup_insert]
  let k := z.insert a (Function.update (blank (s.reg head)) 4 (.ptr b))
  let t : Host R := ⟨v.reg,k ∪ frame⟩
  have edit : Blocks.Rewrite z k [a] := Blocks.Rewrite.patch atA rfl
  have ev : Step P (pc P i 6) (entry P j) v t := by
    have last : (program P).code (pc P i 6)=.write (reg d) 4 tmp (entry P j) := code 6
    simp [Step,Routine.state,Routine.machine,PointerMachine.step,last,lo,heap',
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some atA),atA,hi,t,k,Finmap.insert_union]
  have before : ∀r∈m,k.lookup r=m.lookup r := by
    intro r hr
    have l : r≠a := fun eq => fresh (eq ▸ hr)
    have h : r≠b := fun eq => newB (eq ▸ hr)
    rw [edit.outside r (by simp [l]),zb,wa,Finmap.lookup_insert_of_ne _ h,Finmap.lookup_insert_of_ne _ l]
  have pair : Pair k a b (fun _ => .nil) := by
    refine ⟨⟨_,Finmap.lookup_insert _,?_⟩,
      ⟨_,(edit.outside _ (by simp [diff])).trans atB,?_⟩⟩ <;> intro f <;> fin_cases f <;> rfl
  have packed_ := (ok.heap.move before).insert (ok.heap.outside fresh) (ok.heap.outside newB) diff pair
  have ts : t.size=v.size := by
    change (k ∪ frame).keys.card=v.heap.keys.card
    rw [heap'];congr 1;ext r; simp [Finmap.mem_keys]
    exact or_congr (show r∈k ↔ r∈z from by change r∈k.keys ↔ r∈z.keys;rw [edit.keys]) Iff.rfl
  refine ⟨t,k,a,_,((go.then_ more).then_ (Trace.step ev (.refl _))).weaken le_rfl ?_,
    ⟨rfl,edit.away away,edit.keep done_,packed_,?_⟩,(ok.heap.outside fresh).1,?_,?_,?_⟩
  · change max (max (s.size+1) (u.size+1)) (max v.size t.size)≤_;omega
  · intro r
    by_cases eq : r=d
    · subst r;rw [Function.update_self];exact lo
    rw [Function.update_of_ne eq]
    exact (held _ (apart _) (head_ne _)).trans
      ((keep _ (reg_inj.ne eq) (head_ne _)).trans (ok.ports _))
  · rw [edit.keys,zb,keys_insert,Finset.card_insert_of_notMem unused,wa,keys_insert,
      Finset.card_insert_of_notMem fresh]
  · rw [edit.keys,zb,wa,keys_insert,keys_insert]
    exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  · constructor
    · intro r row rd
      exact ⟨_,(before _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,rfl⟩
    · intro i hi off
      exact ⟨before _ hi,off.add (a:=a) (b:=b) (fun eq => fresh (eq ▸ hi)) (fun eq => newB (eq.symm ▸ hi)) _⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

module
public import DCH.Unified.Merger.DisjointCore.Fields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

variable {n : ℕ} (kids : Fields n) (j : Fin 10)

/-- A component consists of its head, the disjoint children of the head,
and the rest of the chain. Back links do not transfer ownership. -/
inductive Chain : Word → Heap → Prop
  | nil : Chain .nil ∅
  | cons {i : ℕ} {r : Row} {a b : Heap}
      (child : kids.owns r a) (rest : Chain (r j) b)
      (fresh : i ∉ b) (sep : a.Disjoint (b.insert i r)) :
      Chain (.ptr i) (a ∪ b.insert i r)

private theorem eraseNew {i : ℕ} {h : Heap} (fresh : i ∉ h) (r : Row) :
    (h.insert i r).erase i = h := by
  apply Finmap.ext_lookup
  intro l
  by_cases e : l = i
  · subst l
    rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
  rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]

def Fields.pop : Routine (n+2) 10 :=
  let p := Fin.last (n+1)
  .seq 0 (rCopy 0 p) (.seq 0 kids.code
    (.seq 0 (rRead p j 0) (.seq 0 (rFree p) (rClear p))))

theorem Fields.pop_runs (s : Store (n+2) 10) {i : ℕ} {r : Row} {a f : Heap}
    (child : kids.owns r a) (fresh : i ∉ f) (sep : a.Disjoint (f.insert i r))
    (heap : s.heap = a ∪ f.insert i r) (cur : s.reg 0 = .ptr i) :
    ∃ t, (kids.pop j).Runs s t (kids.rate*(1+a.keys.card)+8) s.size ∧
      t.heap = f ∧ t.reg 0 = r j ∧ t.reg (Fin.last (n+1)) = .nil := by
  let p := Fin.last (n+1)
  have ne : (0 : Fin (n+2)) ≠ p := by
    intro e
    have := congrArg Fin.val e
    simp [p] at this
  obtain ⟨u,call,hu,base⟩ := kids.sound (s.put p (s.reg 0)) (i:=i) child heap sep
    (by simp [Store.put,p,cur]) (Finmap.lookup_insert _)
  have rd : u.heap.lookup i = some r := by rw [hu,Finmap.lookup_insert]
  let v := u.put 0 (r j)
  have vp : v.reg p = .ptr i := by
    simp only [v,Store.put,Function.update_of_ne ne.symm]
    exact base
  let z : Store (n+2) 10 := ⟨v.reg,v.heap.erase i⟩
  have free := rFree_runs v p vp (Finmap.mem_of_lookup_eq_some rd)
  have last := Routine.seq_runs 0 free (rClear_runs z p)
  have read := Routine.seq_runs 0 (rRead_runs u p j 0 base rd) last
  have all := Routine.seq_runs 0 (rCopy_runs s 0 p) (Routine.seq_runs 0 call read)
  have us : u.size ≤ s.size := call.output_size
  have zs : z.size ≤ u.size := free.output_size
  refine ⟨_,all.mono (by omega) ?_,?_,?_,by simp [Store.put,p]⟩
  · change max s.size (max s.size (max u.size (max u.size z.size))) ≤ _
    omega
  · change (u.heap.erase i) = _
    rw [hu,eraseNew fresh]
  simp [Store.put,ne,z,v]

def Fields.walk : Routine (n+2) 10 := repeatWhileNeq 0 (Fin.last (n+1)) 0 (kids.pop j)

theorem Fields.walk_runs {w : Word} {h : Heap} (c : Chain kids j w h)
    (s : Store (n+2) 10) {f : Heap} (heap : s.heap = h ∪ f)
    (sep : h.Disjoint f) (cur : s.reg 0 = w) (zero : s.reg (Fin.last (n+1)) = .nil) :
    ∃ t, (kids.walk j).Runs s t ((kids.rate+10)*h.keys.card+1) s.size ∧ t.heap = f := by
  induction c generalizing s with
  | nil =>
    refine ⟨s,?_,by simpa using heap⟩
    simpa [Fields.walk] using (whileNeq_done (g:=0) (body:=kids.pop j) (cur.trans zero.symm))
  | @cons i r a b child _ fresh ab ih =>
    obtain ⟨af,bf⟩ := rows_disjoint_union_left.mp sep
    have nf : i ∉ f := bf i (Finmap.mem_insert.mpr (.inl rfl))
    rw [Finmap.union_assoc,← Finmap.insert_union] at heap
    have dis : a.Disjoint ((b ∪ f).insert i r) := by
      rw [Finmap.insert_union]
      exact rows_disjoint_union_right.mpr ⟨ab,af⟩
    obtain ⟨u,one,hu,next,nil⟩ := kids.pop_runs j s child
      (by simp [fresh,nf]) dis heap cur
    obtain ⟨t,go,out⟩ := ih u hu (fun _ m => bf _ (Finmap.mem_insert.mpr (.inr m))) next nil
    have size := one.output_size
    refine ⟨t,(whileNeq_step (by rw [cur,zero];simp) one go).mono ?_ (by omega),out⟩
    rw [rows_union_card ab,keys_insert_card_of_notMem _ (by simpa only [Finmap.mem_keys] using fresh)]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

def Fields.chain : Destructor (n+1) where
  owns := Chain kids j
  code := .seq 0 (rClear (Fin.last (n+1))) (kids.walk j)
  rate := kids.rate+10
  sound := by
    intro s h f rep heap sep
    have ne : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
      intro e
      have := congrArg Fin.val e
      simp at this
    obtain ⟨t,go,out⟩ := kids.walk_runs j rep (s.put (Fin.last (n+1)) .nil) heap sep
      (by simp [Store.put,ne]) (by simp [Store.put])
    refine ⟨t,(Routine.seq_runs 0 (rClear_runs s _) go).mono ?_ (max_le le_rfl le_rfl),out⟩
    rw [Nat.mul_add _ 1, Nat.mul_one]
    omega

end DCH.Unified.Merger.DisjointCore

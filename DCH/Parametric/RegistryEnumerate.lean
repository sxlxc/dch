module

public import DCH.Parametric.RegistryCopy
import Mathlib.Tactic

/-! Enumerate a complete physical incidence list in logical order. The
native traversal follows predecessor links and prepends descriptors, so a
later redistribution can freely retarget the original incidence entries. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

private theorem chained (a : Ref) (xs : List Ref) (m : Fields) (valid : ∀x y,(x,y)∈walk a xs → m.prev y=x) :
    (a::xs).IsChain (fun x y => m.prev y=x) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    exact List.isChain_cons_cons.mpr ⟨valid _ _ List.mem_cons_self,ih _ (fun j k hk => valid j k (.tail _ hk))⟩

theorem backward {m book} (rep : Incidence.Rep m book) (u : ℕ) :
    (Ref.head u::((book u).map Ref.line).reverse).IsChain (fun x y => m.prev x=y) := by
  let xs := (book u).map Ref.line
  have whole := chained (.head u) (xs++[Ref.head u]) m (fun x y h => (rep.linked u x y h).2)
  have rev := (List.isChain_reverse (R:=fun x y => m.prev x=y)).mpr whole
  change ((Ref.head u::xs++[Ref.head u]).reverse).IsChain _ at rev
  apply List.IsChain.left_of_append (l₂:=[Ref.head u])
  simpa [xs] using rev

theorem collect_runs (s : Mem) {c e base state k cur} (rs : List Ref) (xs : List Entry)
    (old : At c e base state) (p : Packet c base s.heap xs) (ready : Ready s c k cur rs.length xs)
    (live : ∀r∈cur::rs,r∈c.nodes.live) (follow : (cur::rs).IsChain (fun x y => (k.get state).prev x=y)) :
    ∃ t out,collect.Runs s t (17*rs.length+1) (s.size+rs.length) ∧ Packet c base t.heap out ∧
      out.map Entry.site=rs.reverse++xs.map Entry.site ∧ t.reg 4=front out ∧ t.reg 0=s.reg 0 := by
  induction rs generalizing s cur xs with
  | nil =>
    have stop : test.target s=some false := by simp [test,Comparison.target,ready.2.2.1,ready.2.1]
    exact ⟨s,xs,(Routine.while_done stop).mono (by simp) (by simp),p,by simp,ready.2.2.2.1,rfl⟩
  | cons r rs ih =>
    have yes : test.target s=some true := by simp [test,Comparison.target,ready.2.2.1,ready.2.1];positivity
    obtain ⟨u,a,first,p',ready',size,root⟩ := iteration_runs old p ready (live _ List.mem_cons_self)
      (live _ (by simp)) (List.isChain_cons_cons.mp follow).1
    obtain ⟨t,out,rest,p'',order,head,root'⟩ := ih u (⟨a,r⟩::xs) p' ready' (fun j hj => live j (.tail _ hj)) (List.isChain_cons_cons.mp follow).2
    have full := Routine.while_step yes first rest
    exact ⟨t,out,full.mono (by simp;omega) (by simp [size];omega),p'',by simpa using order,head,root'.trans root⟩

def begin_ (k : Lane) : Code := ops [.read 0 k.slot 1,.read 1 2 2,.assignment (.constant 0 3),.assignment (.clear 4),.assignment (.constant 1 6)]
def enumerate (k : Lane) := Routine.seq 3 ((begin_ k).code 3) collect

theorem enumerate_runs (s : Mem) {c e state u book} (old : At c e s.heap state) (k : Lane) (rep : Incidence.Rep (k.get state) book)
    (scope : Incidence.Native.Scoped (c.sites k) book) (room : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    ∃ t xs,(enumerate k).Runs s t (12+17*(book u).length) (s.size+(book u).length) ∧ Packet c s.heap t.heap xs ∧
      xs.map Entry.site=(book u).map Ref.line ∧ t.reg 4=front xs ∧ t.reg 0=s.reg 0 := by
  obtain ⟨row,rd,ports⟩ := old.descriptors _ room
  have links := old.lanes k _ room
  change s.heap.lookup (c.link k (.head u))=some _ at links
  let rs := ((book u).map Ref.line).reverse
  let b := ((((s.put 1 (.ptr (c.link k (.head u)))).put 2 (.scalar (book u).length)).put 3 (.scalar 0)).put 4 .nil).put 6 (.scalar 1)
  have start : (begin_ k).exec s=some b := by
    simp [begin_,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,ports,links,Incidence.Native.values,Incidence.Native.aux,rep.size,b]
  have ready : Ready b c k (.head u) rs.length [] := ⟨rfl,by simp [b,rs,Store.put],rfl,rfl,rfl⟩
  have live (r) (hr : r∈Ref.head u::rs) : r∈c.nodes.live := by
    rcases List.mem_cons.mp hr with eq|h
    · exact eq ▸ room
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h);exact (scope _ _ mem).2
  obtain ⟨t,out,walk,packet,order,head,root⟩ := collect_runs b rs [] old (Packet.nil c _) ready live (backward rep u)
  have full := Routine.seq_runs 3 ((begin_ k).sound 3 start).1 walk
  exact ⟨t,out,full.mono (by change 10+1+(17*rs.length+1)≤_;simp [rs];omega) (by change max s.size (s.size+rs.length)≤_;simp [rs]),packet,
    by simpa [rs] using order,head,root⟩

end DCH.IntervalTree.Registry.Native

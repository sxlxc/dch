module

public import DCH.Parametric.RegistryDomain
import Mathlib.Tactic

/-! Installing the four rows emitted by allocation extends the represented
registry without changing any membership. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence
open scoped Classical

private theorem ite_true_local {α : Type} (r : Ref) (x y : α) : (if r=r then x else y)=x := by simp

def moreExtra (e : Extra) (r : Ref) : Extra := fun k => Function.update (e k) r (fun _ => .nil)

theorem Built.enrol {base h origin x y d f c e state r} (ok : Built base h origin x y (tagValue r) d (lanes f))
    (old : At c e base state) (closed : Closed c state) (unused : r∉c.nodes.live) :
    let c' := extendedDirectory c r (index d f) (ok.fresh_for old) ok.injective
    At c' (moreExtra e r) h state ∧ Closed c' state := by
  let c' := extendedDirectory c r (index d f) (ok.fresh_for old) ok.injective
  have node (q : Ref) : c'.nodes.address q=if q=r then d else c.nodes.address q := by
    change Function.update (loc c none) r (index d f none) q=_;simp [Function.update_apply,loc,index]
  have link (k : Lane) (q : Ref) : c'.link k q=if q=r then f k else c.link k q := by
    change Function.update (loc c (some k)) r (index d f (some k)) q=_;simp [Function.update_apply,loc,index]
  have site {q} (live : q∈c.nodes.live) : q≠r := fun eq => unused (eq ▸ live)
  have laneMem (k : Lane) : (k,f k)∈lanes f := by cases k <;> simp [lanes]
  have origin_ (k : Lane) (i : ℕ) : Incidence.Native.ownerWord (c'.sites k) ((k.get state).owner i)=
      Incidence.Native.ownerWord (c.sites k) ((k.get state).owner i) := by
    cases eq : (k.get state).owner i with
    | none => rfl
    | some u =>
      change Word.ptr (c'.link k (.head u))=_
      rw [link,ite_eq_right (fun hit => (site (old.room k i u eq) hit).elim)];rfl
  have same (k : Lane) {q} (hq : q∈c.nodes.live) :
      Incidence.Native.values (c'.sites k) (k.get state) (c'.tail (moreExtra e r) k) q=
      Incidence.Native.values (c.sites k) (k.get state) (c.tail e k) q := by
    have ne := site hq
    have fwd := site ((closed k).1.sends q hq)
    have rev := site ((closed k).2.sends q hq)
    have rest : Incidence.Native.aux (c'.sites k) (k.get state) q=Incidence.Native.aux (c.sites k) (k.get state) q := by
      cases q with | head u => rfl | line i => exact origin_ k i
    simp only [Incidence.Native.values,rest]
    simp [Directory.sites,Directory.tail,moreExtra,link,node,fwd,rev,ne]
  have freshLane (k : Lane) : Incidence.Native.values (c'.sites k) (k.get state) (c'.tail (moreExtra e r) k) r=
      blankLink (f k) d (tagValue r) := by
    have rest : Incidence.Native.aux (c'.sites k) (k.get state) r=tagValue r := by
      cases r with
      | head u => have eq := unused_count (k:=k) old unused;simp [Incidence.Native.aux,eq,tagValue]
      | line i => have eq := unused_owner (k:=k) old unused;simp [Incidence.Native.aux,eq,tagValue,Incidence.Native.ownerWord]
    simp only [Incidence.Native.values,rest]
    simp [blankLink,(closed k).1.outside _ unused,(closed k).2.outside _ unused,Directory.tail,
      Directory.sites,moreExtra,link,node]
  constructor
  · change At c' (moreExtra e r) h state
    refine ⟨?_,?_,?_⟩
    · intro q hq
      change q∈insert r c.nodes.live at hq
      rcases Finset.mem_insert.mp hq with eq|held
      · subst q;obtain ⟨row,rd,_,_,_,slots⟩ := ok.header
        exact ⟨row,by rw [node r,ite_true_local];exact rd,fun k => by rw [link k r,ite_true_local];exact slots k _ (laneMem k)⟩
      · obtain ⟨row,rd,ports⟩ := old.descriptors q held
        exact ⟨row,by rw [node q,ite_eq_right (fun eq => (site held eq).elim)];exact (ok.unchanged _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,
          fun k => by rw [link k q,ite_eq_right (fun eq => (site held eq).elim)];exact ports k⟩
    · intro k q hq
      change h.lookup (c'.link k q)=_
      change q∈insert r c.nodes.live at hq
      rcases Finset.mem_insert.mp hq with eq|held
      · subst q;rw [link k r,ite_true_local,freshLane];exact ok.links k _ (laneMem k)
      · have rd := old.lanes k q held
        rw [link k q,ite_eq_right (fun eq => (site held eq).elim),same k held];exact (ok.unchanged _ (Finmap.mem_of_lookup_eq_some rd)).trans rd
    · intro k
      obtain ⟨b,rep,scope⟩ := old.books k
      exact ⟨b,rep,fun u i hi => ⟨Finset.mem_insert_of_mem (scope u i hi).1,Finset.mem_insert_of_mem (scope u i hi).2⟩⟩
  · intro k;exact ⟨(closed k).1.grow r,(closed k).2.grow r⟩

end DCH.IntervalTree.Registry.Native

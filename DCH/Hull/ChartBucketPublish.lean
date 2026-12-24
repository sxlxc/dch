module

public import DCH.Hull.ChartBucketRevision
import Mathlib.Tactic

/-! Publish a new chunk by following a line descriptor to its actual
incidence row and storing both endpoint handles in fields four and five.
The actual, canonical and settled lists retain all their links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Incidence (Ref)
open IntervalTree.Incidence.Native (values Patch changes changes_at Framed Holds stores stores_exec)
open BucketMemory.Native (LinksChange)
open Merger.Physical.BridgeCode (Script ops Atom)
open scoped Classical

def Config.publish (c : Config) (i : ℕ) (a b : Word) : Config :=
  {c with extra := fun k r =>
    if k = .actual ∧ r = .line i then ![a,b] else c.extra k r}

def publish {R} (p low high tmp : Fin R) : Script R 6 :=
  .seq (.atom (.read p 0 tmp)) (ops [.write tmp 4 low,.write tmp 5 high])

private def edits {R} (tmp low high : Fin R) (i : ℕ) (a b : Word) : List (Patch R) :=
  [⟨.line i,4,a,tmp,low⟩,⟨.line i,5,b,tmp,high⟩]

private theorem edited_values {R} (tmp low high : Fin R) (i : ℕ) (a b : Word)
    (c : Config) (l : Registry.State) :
    let d := c.registry
    changes (values (d.sites .actual) l.actual (d.tail c.extra .actual)) (edits tmp low high i a b)=
      values (d.sites .actual) l.actual (d.tail (c.publish i a b).extra .actual) := by
  funext r j
  dsimp only [edits,changes,List.foldl_cons,List.foldl_nil]
  simp only [changes_at]
  by_cases eq : r = .line i <;> fin_cases j <;>
    simp [eq,values,Config.publish,Registry.Native.Directory.tail]

variable {c : Config} {h k : Rows 6} {m : Fleet} {epoch : Epoch} {i : ℕ}

private theorem registered {a b : Word} (old : At c h m epoch)
    (replace : Holds (c.registry.sites .actual) k
      (values (c.registry.sites .actual) epoch.db.links.actual
        (c.registry.tail (c.publish i a b).extra .actual)))
    (frame : Framed (c.registry.sites .actual) h k) :
    LinksChange c.registry (c.publish i a b).extra h k epoch.db.links := by
  refine ⟨⟨?_,?_,old.joint.registry.books⟩,old.joint.closed,frame.1,
    fun j miss => frame.2 j (fun hit => miss (c.registry.inside .actual hit))⟩
  · intro r hr
    obtain ⟨row,rd,links⟩ := old.joint.registry.descriptors r hr
    have away := Finset.disjoint_left.mp (c.registry.separate .actual)
      (Finset.mem_image_of_mem c.registry.nodes.address hr)
    exact ⟨row,(frame.2 _ away).trans rd,links⟩
  · intro lane
    by_cases eq : lane = .actual
    · subst lane;exact replace
    · intro r hr
      have no := Finset.disjoint_left.mp (c.registry.split _ _ eq)
        (Finset.mem_image_of_mem (c.registry.link lane) hr)
      have tail : c.registry.tail (c.publish i a b).extra lane=c.registry.tail c.extra lane := by
        funext j
        simp [Registry.Native.Directory.tail,Config.publish,eq]
      rw [tail]
      exact (frame.2 _ no).trans (old.joint.registry.lanes _ _ hr)

theorem after_publish {a b : Word} (old : At c h m epoch)
    (delta : LinksChange c.registry (c.publish i a b).extra h k epoch.db.links) :
    let next := c.publish i a b
    next.step h k m m epoch.db ∧ At next k m epoch ∧ next.space k m=c.space h m := by
  let next := c.publish i a b
  have stable (r) (hr : r∈c.pages) (j) (hj : j∈(m r).region r) : k.lookup j=h.lookup j :=
    delta.same j (fun mem => Finset.disjoint_right.mp old.joint.apart
      (Finset.mem_biUnion.mpr ⟨r,hr,hj⟩) (Finset.mem_union_right _ mem))
  have free (r) (hr : r∈c.registry.nodes.live) :
      c.registry.nodes.address r∉c.registry.areaAll := by
    have no (j : Registry.Native.Lane) := Finset.disjoint_left.mp (c.registry.separate j)
      (Finset.mem_image_of_mem c.registry.nodes.address hr)
    simp only [Registry.Native.Directory.areaAll,Finset.mem_union,not_or]
    exact ⟨⟨no _,no _⟩,no _⟩
  have step : next.step h k m m epoch.db := by
    refine ⟨⟨delta.registry,delta.closed,old.joint.labels.mono (fun r hr => delta.same _ (free _ hr)),
      ⟨fun r hr => ResidentFleet.slot_mono (old.joint.fleet.slots _ hr) (stable r hr),old.joint.fleet.apart⟩,
      old.joint.apart,old.joint.allocated⟩,old.aligned,⟨by rw [delta.keys],?_⟩,fun _ => rfl,
      fun r hr => stable r hr _ (Finset.mem_insert_self ..),?_,fun _ _ => rfl,
      fun r hr => delta.same _ (free _ hr)⟩
    · intro j _ outside
      exact delta.same j (fun mem => outside (Finset.mem_union_right _ (Finset.mem_union_right _ mem)))
    · intro j hj
      rw [stable _ hj (m j).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names])]
  have before : Routing next h m epoch := ⟨old.routing.rows,old.routing.active⟩
  exact ⟨step,⟨before.after step,step.joint,step.aligned,old.valid,old.distinct,old.bound⟩,
    congrArg (·+BucketMemory.Native.capacity c.pages m) step.overhead_eq⟩

theorem publish_runs {R} (s : Store R 6) (old : At c s.heap m epoch) (line : c.line i)
    (p low high tmp : Fin R) (lo : low≠tmp) (hi : high≠tmp)
    (ptr : s.reg p=.ptr (c.registry.nodes.address (.line i))) :
    let n := c.publish i (s.reg low) (s.reg high)
    ∃t,((publish p low high tmp).code tmp).Runs s t 6 s.size ∧
      n.step s.heap t.heap m m epoch.db ∧ At n t.heap m epoch ∧ n.space t.heap m=c.space s.heap m := by
  obtain ⟨row,rd,ports⟩ := old.joint.registry.descriptors _ line
  let v := s.put tmp (.ptr (c.registry.link .actual (.line i)))
  have read_ : (Script.atom (.read p 0 tmp) : Script R 6).exec s=some v := by
    simp [Script.exec,Atom.exec,ptr,rd,show row 0=_ from ports .actual,v]
  let ws := edits tmp low high i (s.reg low) (s.reg high)
  have ready : ∀w∈ws,w.ready (c.registry.sites .actual) v.reg := by
    simp [ws,edits,Patch.ready,v,Store.put,lo,hi,Registry.Native.Directory.sites,line]
  obtain ⟨t,ev,_,held,frame⟩ := stores_exec (s:=v) ws (old.joint.registry.lanes .actual) ready
  unfold ws at held
  rw [Registry.Native.Lane.get,edited_values] at held
  have out := after_publish old (registered old held frame)
  have wrote : (publish p low high tmp).exec s=some t := by
    rw [publish,Script.exec,read_]
    exact ev
  exact ⟨t,((publish p low high tmp).sound tmp wrote).1,out⟩

end DCH.Primal.Physical.ChartIndex.Buckets

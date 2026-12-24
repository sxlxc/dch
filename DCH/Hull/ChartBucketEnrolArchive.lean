module

public import DCH.Hull.ChartBucketLeafSeed
import Mathlib.Tactic

/-! Enroll the fresh page without moving any previously registered line
or invalidating an old extent. Pending retirements and raw report stacks
survive the extension of the directory. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Enrol
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row Site)
open Sentinels.Symbolic (Report)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical

variable {c : Config} {m : Fleet} {q q' h k : Rows 6} {epoch : Epoch} {u r a : ℕ}
variable {v : Fin 6→Word} {d : Book} {fb : Row} {ticket : Point→ℕ} {w : Word} {db : DB}

theorem enlarge (old : Archive c h m epoch q fb) (read : Preserves q' h)
    (keep : Preserves q q') (away : Disjoint q'.keys (c.area m)) :
    Archive c h m epoch q' fb := by
  refine ⟨old.index,old.dense,old.fallback,read,away,fun j hj => (old.endpoints j hj).mono keep,?_⟩
  intro i hi
  obtain ⟨p,e,z,x,y,rd,arg,hit,lo,up,l,b⟩ := old.limits i hi
  exact ⟨p,e,z,x,y,rd,arg,keep _ _ hit,lo,up,l.mono keep,b.mono keep⟩

def Extent (tag : Point→ℕ) (h q : Rows 6) (fb : Row) (a : ℕ) (s : Sentinels.Symbolic.Site) :=
  let site := Site.named tag s
  ∃p e z x y,h.lookup a=some p ∧ p 3=.ptr e ∧ q.lookup e=some z ∧
    z 2=.ptr x ∧ z 3=.ptr y ∧ SideAt fb tag q x (.key site.lo) ∧ SideAt fb tag q y (.key site.hi)

theorem Added.archive (add : Added c u r h k epoch.db d v) (old : Archive c h m epoch q fb)
    (slot : Vacant c m h r a) (rd : h.lookup r=some v) (unused : ¬c.active u)
    (off : r∉q.keys) (private_ : a∉q.keys) (root : Word) (tree : Sentinels.Symbolic.State)
    (site : Extent c.tag h q fb a (tree.extents u))
    (same : ∀j,c.active j → tree.extents j=epoch.tree.extents j)
    (route : Routing (expand c d u r root) k (extend m r a) {epoch with tree := tree}) :
    Archive (expand c d u r root) k (extend m r a) {epoch with tree := tree} q fb := by
  have kept : Preserves q k := by
    intro j row hit
    have live := old.reads j row hit
    exact (add.same _ (Finmap.mem_of_lookup_eq_some live)
      (fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some hit))).trans live
  have away : Disjoint q.keys ((expand c d u r root).area (extend m r a)) := by
    apply Finset.disjoint_left.mpr
    intro j hj
    exact add.free slot root (Payload.kept old.reads hj) (fun eq => off (eq ▸ hj))
      (fun eq => private_ (eq ▸ hj)) (Finset.disjoint_left.mp old.apart hj)
  refine ⟨⟨route,add.page old.index slot rd unused,add.aligned old.index slot unused,
    old.index.valid,old.index.distinct,?_⟩,old.dense,old.fallback,kept,away,?_,?_⟩
  · intro j hj
    rcases (add.head_iff j).mp hj with eq|prior
    · subst j
      change (epoch.db.heaps u).epoch.history≤_
      rw [(dormant old.index unused).2.1];exact Nat.zero_le _
    · exact old.index.bound _ prior
  · intro j hj
    obtain ⟨l,b,left,right,lo,hi⟩ := (old.endpoints j hj).keys
    refine ⟨l,b,?_,?_,lo,hi⟩
    · simpa [expand,Registry.Native.moreExtra] using left
    · simpa [expand,Registry.Native.moreExtra] using right
  · intro j hj
    change Extent c.tag k q fb (extend m r a (Function.update c.page u r j)).header (tree.extents j)
    rcases (add.head_iff j).mp hj with eq|prior
    · subst j
      rw [Function.update_self,extend,Function.update_self]
      obtain ⟨p,e,z,x,y,hd,rest⟩ := site
      exact ⟨_,_,_,_,_,(add.same _ (Finmap.mem_of_lookup_eq_some hd) slot.page.distinct.symm).trans hd,rest⟩
    · rw [Function.update_of_ne (fun (eq : j=u) => unused (eq ▸ prior)),extend,
        Function.update_of_ne (slot.fresh old.index _ prior),same _ prior]
      obtain ⟨p,e,z,x,y,hd,rest⟩ := old.limits _ prior
      have live : (m (c.page j)).header∈c.area m := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨_,old.index.joint.allocated _ prior,
          Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
      exact ⟨_,_,_,_,_,(add.same _ (Finmap.mem_of_lookup_eq_some hd)
        (fun eq => slot.free (eq ▸ live))).trans hd,rest⟩

theorem Added.lines (add : Added c u r h k db d v) (root : Word) (keep : Preserves q q')
    {ids} (stack : Packet.LineStack c q w ids) : Packet.LineStack (expand c d u r root) q' w ids := by
  induction ids generalizing w with
  | nil => exact stack
  | cons j js ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,(add.line_iff _).mpr live,
      ptr.trans (congrArg Word.ptr (add.old _ live).symm),ih tail⟩

theorem Added.arcs (add : Added c u r h k db d v) (root : Word) (keep : Preserves q q')
    {xs} (stack : Packet.ArcStack c q fb ticket w xs) :
    Packet.ArcStack (expand c d u r root) q' fb ticket w xs := by
  induction xs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,pair,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,(add.line_iff _).mpr live,
      ptr.trans (congrArg Word.ptr (add.old _ live).symm),Payload.pair_mono pair keep,ih tail⟩

theorem Added.reports (add : Added c u r h k db d v) (root : Word) (keep : Preserves q q')
    {rs : List Report} (stack : Stream.Input c q fb ticket w rs) :
    Stream.Input (expand c d u r root) q' fb ticket w rs := by
  induction rs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,pair,arcs,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,Payload.pair_mono pair keep,add.arcs root keep arcs,ih tail⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Enrol

module

public import DCH.Hull.ChartBucketLeafTip
import Mathlib.Tactic

/-! Prepare the leaf in both physical formats before adding the
incidence links. The projected bounds below are the concrete input
required by the ordinary and historical parent routines. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic.RecordKeys.HierarchySeekMachine (Held)
open Sentinels.Symbolic.RecordKeys.NavigationBuildMachine (Bounds)
open Sentinels.Symbolic (Leaf)
open Registry.Native (Mem)
open BucketMemory.Native.Historical (Preserves SideAt)
open Enrol (Book Added expand extend Vacant)
open Incremental.ResidentBase (Image Stored emptyImage)
open scoped Classical

variable {c : Config} {m : Fleet} {q h k b : Rows 6} {epoch : Epoch} {u r a i l n z f e : ℕ}
variable {v : Row} {d : Book} {fb : Record} {x : Leaf}

def decorated (a f : ℕ) := Function.update (page a) 3 (Word.ptr f)
def prepare : Program := .seq 13 allocate Tip.program

structure Seed (c : Config) (epoch : Epoch) (q : Rows 6) (fb : Record) (x : Leaf) (m : Fleet)
    (h k : Rows 6) (r a l e f : ℕ) (q' : Rows 6) : Prop where
  state : Archive c k m epoch q' fb
  prior : Preserves h k
  fresh : r∉h.keys
  keep : Preserves q q'
  vacant : Vacant c m k r a
  off : r∉q'.keys
  free : a∉q'.keys
  header_ : k.lookup a=some (header e)
  page_ : k.lookup r=some (decorated a f)
  limits : q'.lookup e=some (side l)
  key : SideAt fb c.tag q' l (.key (Key.named c.tag x))
  nil_ : Held (Arena.project q') l 3 .nil
  available : ∃(w : Rows 6) (p y : ℕ),r∈w.keys ∧ Tip.Built w k (Key.named c.tag x) (page a) r p y f
  space : c.space k m≤c.space h m+7

theorem Tip.Built.space {key : Key} (tip : Tip.Built h k key v r n z f) (c : Config) (m : Fleet) :
    c.space k m≤c.space h m+3 := by
  have cover : k.keys\c.area m⊆insert f (insert z (insert n (h.keys\c.area m))) := by
    rw [tip.keys];intro j hj
    simp only [Finset.mem_sdiff,Finset.mem_insert] at hj ⊢;tauto
  have bound := Finset.card_le_card cover
  have one := Finset.card_insert_le n (h.keys\c.area m)
  have two := Finset.card_insert_le z (insert n (h.keys\c.area m))
  have three := Finset.card_insert_le f (insert z (insert n (h.keys\c.area m)))
  unfold Config.space BucketMemory.Native.overhead
  unfold Config.area at bound one two three
  omega

theorem prepare_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (x : Leaf) (arg : s.reg 1=.ptr i) (key : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃t r a l e f q',prepare.Runs s t 95 (s.size+7) ∧ t.reg 0=.ptr r ∧
      Seed c epoch q fb x m s.heap t.heap r a l e f q' := by
  obtain ⟨_,_,_,rd,_⟩ := key.1
  rw [Arena.project_lookup] at rd
  obtain ⟨v,hit,_⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨w,l,e,a,r,first,page_,saved,made⟩ := allocate_runs s arg (old.reads _ _ hit)
  have stored := key.mono (h:=q) (k:=w.heap) (fun j row rd => made.earlier _ _ (old.reads _ _ rd))
  obtain ⟨t,n,z,f,second,ptr,_,tip⟩ := Tip.program_runs w _ saved stored.1 page_ made.node
  have slot := made.vacant old.index
  let q' := payloadRows q v l e
  obtain ⟨keep,live,away,off,private_⟩ := made.extra old
  have prior : Preserves s.heap t.heap := by
    intro j row read
    have now := made.earlier _ _ read
    have diff : j≠r := fun eq => made.fresh r (by simp) (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (tip.same _ (Finmap.mem_of_lookup_eq_some now) diff).trans now
  have live' : Preserves q' t.heap := by
    intro j row read
    have now := live j row read
    have diff : j≠r := fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (tip.same _ (Finmap.mem_of_lookup_eq_some now) diff).trans now
  have ne : l≠e := by
    have := made.apart
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this
    exact this.1.1
  have clone : q'.lookup l=some (cut v) := (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)
  obtain ⟨copy_,nil_⟩ := clone_correct key hit keep clone
  have head := (tip.same _ (Finmap.mem_of_lookup_eq_some made.heap) slot.page.distinct.symm).trans made.heap
  have vacant : Vacant c m t.heap r a := by
    refine ⟨⟨⟨_,tip.resident,rfl,rfl⟩,⟨_,head,rfl,rfl,rfl,?_⟩,Stored.empty _,slot.page.distinct,
      slot.page.resident_external,slot.page.header_external,slot.page.count⟩,slot.free,slot.blank⟩
    simp [header]
  have run := Routine.seq_runs 13 first second
  have sz := first.output_size
  refine ⟨t,r,a,l,e,f,q',run.mono (by decide) (by omega),ptr,
    Enrol.enlarge (lift_archive old prior) live' keep away,prior,made.fresh r (by simp),keep,vacant,off,private_,head,
    tip.resident,Finmap.lookup_insert _,copy_,nil_,⟨w.heap,n,z,Finmap.mem_of_lookup_eq_some made.node,tip⟩,?_⟩
  exact (tip.space c m).trans (Nat.add_le_add_right (made.cost c m) _)


/-- This form allows the parent builder to choose its own tree-valued
address maps. Only their values at the new leaf matter. -/
structure Available (tag : Point→ℕ) (fb : Record) (h : Rows 6) (x : Leaf) (r l : ℕ) : Prop where
  bound : ∀ {α : Type} (addr slot : α→ℕ) (p : α),addr p=r → slot p=l →
    Bounds addr slot fb tag (Arena.project h) ⟨p,Key.named tag x,Key.named tag x⟩
  closed : Held (Arena.project h) l 3 .nil

theorem Seed.published {q'} (seed : Seed c epoch q fb x m h k r a l e f q')
    (add : Added c u r k b epoch.db d (decorated a f)) :
    Available c.tag fb b x r l := by
  obtain ⟨w,p,y,old,made⟩ := seed.available
  have keep (j) (hj : j∈[p,y,f]) : b.lookup j=k.lookup j := by
    apply add.same
    · rw [made.keys]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      simp only [Finset.mem_insert]
      tauto
    · exact fun eq => made.fresh _ hj (eq ▸ old)
  have live : Preserves q' b := by
    intro j row read
    have now := seed.state.reads j row read
    have diff : j≠r := fun eq => seed.off (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (add.same _ (Finmap.mem_of_lookup_eq_some now) diff).trans now
  have head := (add.same _ (Finmap.mem_of_lookup_eq_some seed.header_) seed.vacant.page.distinct.symm).trans seed.header_
  have side_ := live _ _ seed.limits
  have key := seed.key.mono live
  constructor
  · intro α addr slot p' site arg
    constructor
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      change ∃v j,(Arena.project b).lookup (addr p')=some v ∧ v 3=.ptr j ∧ _
      rw [site]
      exact ⟨_,f,data add.back,rfl,made.ref_after keep addr p' site⟩
    · change ∃i z t,Held _ (addr p') 1 (.ptr i) ∧ Held _ i 3 (.ptr z) ∧ Held _ z 2 (.ptr (slot p')) ∧
        Held _ z 3 (.ptr t) ∧ Sentinels.Symbolic.RecordKeys.PageKeyMachine.CutAt _ _ (slot p') _ ∧ _
      rw [site,arg]
      exact ⟨a,e,l,⟨_,data add.back,rfl⟩,⟨_,data head,rfl⟩,⟨_,data side_,rfl⟩,
        ⟨_,data side_,rfl⟩,key.1,key.1,key.2,key.2⟩
  · apply seed.nil_.mono
    intro j row hit
    obtain ⟨v,rd,rfl⟩ := Numeric.physical hit
    exact data (live _ _ rd)

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage

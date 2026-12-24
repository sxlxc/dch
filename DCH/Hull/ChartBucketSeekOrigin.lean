module

public import DCH.Hull.ChartBucketSeekEnroll
public import DCH.Hull.ChartBucketSeekWire
import Mathlib.Tactic

/-! The two initial terminal descriptors are physically different,
as witnessed by the numeric query links and their registry backlinks.
The allocation receipt gives the whole writable layout of the parent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
open NavigationChildren (Cell cells Spine)
open PairPage (Seat Named Child Built)
open HierarchySeekMachine (Held)
open scoped Classical

variable {h k g : Rows 6} {c : Config} {x y : Child} {u r d a l b : ℕ} {ord nav : List ℕ}
    {db : DB} {book : Enrol.Book} {v : Fin 6→Word} {fb : Row} {cs : List Cell}

theorem descriptor_cell {i : ℕ} (seat : Seat c h fb x l)
    (ptr : Held (Arena.project h) (c.page x.1) 3 (.ptr i)) :
    ∃row j,(Arena.project (F:=4) h).lookup i=some row ∧ row 2=.ptr j ∧
      Held (Arena.project h) j 2 (.ptr (c.page x.1)) := by
  obtain ⟨p,d,rd,tag,ref⟩ := seat_read seat
  obtain rfl := descriptor (b:=d) ptr ⟨_,LeafPage.data rd,tag⟩
  obtain ⟨_,_,j,desc,_,_,tip⟩ := ref.read
  refine ⟨_,j,desc,rfl,?_⟩
  simp only [PairPage.item,entry,QueryPageMachine.directory] at tip
  cases tip with
  | tip cell => exact ⟨_,cell,rfl⟩

theorem distinct {i j} (left : Seat c h fb x l) (right : Seat c h fb y b) (ne : x.1≠y.1)
    (first : Held (Arena.project h) (c.page x.1) 3 (.ptr i))
    (last : Held (Arena.project h) (c.page y.1) 3 (.ptr j)) : i≠j := by
  rintro rfl
  obtain ⟨p,j,rd,tag,_,pr,pv⟩ := descriptor_cell left first
  obtain ⟨w,n,hit,link,_,wr,wv⟩ := descriptor_cell right last
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  obtain rfl := Word.ptr.inj (tag.symm.trans link)
  obtain rfl := Option.some.inj (pr.symm.trans wr)
  have same := Word.ptr.inj (pv.symm.trans wv)
  obtain ⟨_,xrd,_,xback⟩ := left.page
  obtain ⟨_,yrd,_,yback⟩ := right.page
  rw [same] at xrd
  obtain rfl := Option.some.inj (xrd.symm.trans yrd)
  exact ne (Incidence.Ref.head.inj (c.registry.nodes.distinct left.live right.live (Word.ptr.inj (xback.symm.trans yback))))

def layout (x : Child) (l b d a : ℕ) (ord nav : List ℕ) (cs : List Cell) : Layout :=
  ⟨d,a,ord,nav,cs,fun j => if j=x.1 then l else b⟩

def Initial (c : Config) (fb : Row) (x y : Child) (l b : ℕ) (h g : Rows 6)
    (r d a : ℕ) (cs : List Cell) (ord nav : List ℕ) :=
  Built (Locate.addr c 0) (PairPage.slots x l b) fb c.tag (PairPage.item c x) (PairPage.item c y) h g r d a cs ord nav

theorem available (made : Initial c fb x y l b h g r d a cs ord nav)
    (add : Enrol.Added c u r g k db book v) :
    Preserves h ((layout x l b d a ord nav cs).kept r k) := by
  intro j row rd
  have mem := Finmap.mem_of_lookup_eq_some rd
  obtain ⟨cell,ordinary,history,site,desc,header⟩ := made.apart _ mem
  have free : j∉(layout x l b d a ord nav cs).mask r := by
    simp [Layout.mask,layout,cell,ordinary,history,site,desc,header]
  rw [Layout.outside _ _ _ free,add.same _ (Payload.kept made.keep mem) site]
  exact made.keep j row rd

theorem connected (made : Initial c fb x y l b h g r d a cs ord nav)
    (add : Enrol.Added c u r g k db book v) (rd : g.lookup r=some v) :
    let z := layout x l b d a ord nav cs
    NavigationRepack.Resident (NavigationSpliceRepack.externalHeap k cs) r d a
      Incremental.ResidentBase.emptyImage 0 ord nav ∧
    Spine k cs ∧ (∃row,k.lookup d=some row ∧ row 4=NavigationChildren.start cs) ∧
    ∀j∈z.mask r,j∈k.keys := by
  have state := enrolled made.created.resident rd add
  have spine : Spine k cs := ⟨made.spine.unique,made.spine.chain.move fun cell m =>
    add.same _ (made.spine.chain.live m) (made.external _ (List.mem_map_of_mem m)).2.2.1⟩
  have clean : NavigationRepack.Resident (NavigationSpliceRepack.externalHeap k cs) r d a
      Incremental.ResidentBase.emptyImage 0 ord nav := by
    apply NavigationSpliceRepack.restrict state cs spine.chain
    intro j mem
    obtain ⟨ordinary,history,site,desc,header⟩ := made.external j mem
    exact ⟨site,desc,header,ordinary,history,by simp⟩
  obtain ⟨hdr,read,ptr⟩ := made.created.head
  have head := (add.same _ (Finmap.mem_of_lookup_eq_some read) state.tip.distinct).trans read
  refine ⟨clean,spine,⟨hdr,head,ptr⟩,?_⟩
  intro j hit
  simp only [layout,Layout.mask,List.mem_cons,List.mem_append] at hit
  rcases hit with eq|eq|eq|(member|member)|member
  · subst j;exact Finmap.mem_of_lookup_eq_some add.back
  · subst j;exact Finmap.mem_of_lookup_eq_some head
  · subst j
    obtain ⟨_,hd,_⟩ := state.base.header
    exact (alive (Finmap.mem_of_lookup_eq_some hd)).1
  · exact (alive (state.nav.managed.live (List.mem_toFinset.mpr member))).1
  · exact state.receipt.managed.live (List.mem_toFinset.mpr member)
  · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp member
    exact spine.chain.live mem

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up

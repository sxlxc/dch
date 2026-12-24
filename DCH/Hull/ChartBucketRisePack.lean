module

public import DCH.Hull.ChartBucketRiseNumeric
public import DCH.Parametric.NavigationPublishSplit
import Mathlib.Tactic

/-! Split one directory on the live heap. The left handle retains its owner
and descriptor, and all six fields outside the old and new directory arenas
agree. The navigation proof excludes the same caller and secondary rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}

open NavigationPublishSplit (Published work footprint)
open NavigationSpliceRepack (projected hide)
open Incremental.ResidentBase (Image emptyImage)
open Shield (More marker Visible)
open NavigationCommit (higher)


/-- Six-field complement of a resident's repackable rows. -/
def spare (h : Rows 6) (r d a : ℕ) (ord nav : List ℕ) :=
  Arena.clearedRows (Arena.clearedRows h ord) (r::d::a::nav)

theorem spare_project (h : Rows 6) (r d a : ℕ) (ord nav : List ℕ) :
    Arena.project (F:=4) (spare h r d a ord nav)=NavigationPublishSplit.available h r d a ord nav :=
  NavigationSpliceRepack.projectedCore ..

theorem spare_kept (h : Rows 6) (r d a : ℕ) (ord nav : List ℕ) :
    Preserves (spare h r d a ord nav) h :=
  fun _ _ hit => localKept h ord _ _ (localKept _ (r::d::a::nav) _ _ hit)

theorem spare_keys (h : Rows 6) (r d a : ℕ) (ord nav : List ℕ) :
    (spare h r d a ord nav).keys=h.keys \ (r::d::a::ord++nav).toFinset := by
  ext j
  simp only [spare,NavigationProtectedRefresh.cleared_keys,Finset.mem_sdiff,
    List.mem_toFinset,List.mem_append,List.mem_cons]
  tauto

theorem spare_fixed {r d a : ℕ} {os ns : List ℕ}
    (proj : NavigationPublishSplit.available k r d a os ns=NavigationPublishSplit.available h r d a ord nav)
    (keep : ∀j row,j≠r → j≠d → j≠a → j∉nav →
      (Arena.clearedRows h ord).lookup j=some row → k.lookup j=some row) :
    spare k r d a os ns=spare h r d a ord nav := by
  rw [←spare_project,←spare_project] at proj
  have keys := congrArg Finmap.keys proj
  rw [Arena.project_keys,Arena.project_keys] at keys
  apply Finmap.ext_lookup
  intro j
  by_cases mem : j∈(spare h r d a ord nav).keys
  · obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    have last := keys.symm ▸ mem
    rw [spare_keys,Finset.mem_sdiff,List.mem_toFinset,List.mem_append] at mem last
    simp only [List.mem_cons,not_or] at mem last
    obtain ⟨_,⟨nr,nd,na,no⟩,nn⟩ := mem
    obtain ⟨_,⟨_,_,_,no'⟩,nn'⟩ := last
    have rd := keep j row nr nd na nn (localKept _ (r::d::a::nav) _ _ hit)
    rw [hit]
    simp [spare,Arena.clearedRows_lookup,nr,nd,na,no',nn',rd]
  · have off : j∉(spare k r d a os ns).keys := by rwa [keys]
    rw [Finmap.lookup_eq_none.mpr off,Finmap.lookup_eq_none.mpr mem]

theorem protected_project (h : Rows 6) (r d a : ℕ) (ord nav : List ℕ) (A : Finset ℕ) :
    Arena.project (F:=4) (mask (spare h r d a ord nav) A) =
      NavigationPublishSplit.available h r d a ord (More A nav) := by
  rw [mask_project,spare_project,NavigationPublishSplit.available,NavigationPublishSplit.available,NavigationPageArena.flat,NavigationPageArena.flat]
  apply Finmap.ext_lookup
  intro i
  simp only [mask_lookup,Arena.clearedRows_lookup,More,List.mem_cons,List.mem_append,Finset.mem_toList]
  split_ifs <;> tauto


theorem repack {r d a len i : ℕ} {v : Image} (s : PairPage.Mem)
    (fallback : Sentinels.Symbolic.RecordKeys.Item α) (xs : List (Sentinels.Symbolic.RecordKeys.Item α))
    (arity : ℕ)
    (resident : NavigationRepack.Resident s.heap r d a v len ord nav)
    (head : ∃row,s.heap.lookup d=some row ∧ row 4=w)
    (dest : s.reg 45=.ptr r) (first : s.reg 17=w) (count : s.reg 40=.scalar (arity:ℝ))
    (ne : xs≠[])
    (tip : Ref addr (NavigationPublishSplit.available s.heap r d a ord (More A nav)) (.tip fallback) i)
    (stream : Forest addr (NavigationPublishSplit.available s.heap r d a ord (More A nav)) w (xs.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (bounds : ∀e∈xs,NavigationBuildMachine.Bounds addr slot_ fb tag (NavigationPublishSplit.available s.heap r d a ord (More A nav)) e)
    (safe : A⊆(Arena.clearedRows s.heap ord).keys) :
    let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
    let N := NavigationTraversal.count st.dir
    ∃ t ol nl,NavigationRepack.program.Runs s t
        (4*ord.length+18*(600*xs.length+14)+4*nav.length+18*(236*N+117)+57)
        (max s.size (s.size-ord.length+1+12*xs.length+5+6*N)) ∧
      t.reg 45=.ptr r ∧ Published addr slot_ fb tag t.heap r d a v len ol nl st w ∧
      Visible addr slot_ fb tag t.heap r a st A ∧
      ol.length≤1+12*xs.length ∧ nl.length≤4+6*N ∧
      t.size+ord.length+nav.length=s.size+ol.length+nl.length ∧
      spare t.heap r d a ol nl=spare s.heap r d a ord nav ∧
      higher t.heap r=higher s.heap r ∧ marker t.heap d=marker s.heap d ∧ Shield.Numeric t.heap d A := by
  have sub : Kept (NavigationPublishSplit.available s.heap r d a ord (More A nav)) (NavigationPublishSplit.available s.heap r d a ord nav) := by
    rw [NavigationPublishSplit.available,NavigationPublishSplit.available,NavigationPageArena.flat,NavigationPageArena.flat]
    exact Shield.narrower A (r::d::a::nav)
  obtain ⟨t,ol,nl,side,lo,hi,root,run,_,_,_,ptr,rep,source,side_,cached,edge,olSize,nlSize,ms,fixed,frame,_,high,owner⟩ :=
    NavigationRepack.repack_preserving_runs addr slot_ id (fun _ : ℕ => 0) s r fallback xs arity ord nav
      resident first (fun z => (ne z).elim) dest count (tip.mono sub) (stream.mono sub)
      (fun e mem => (bounds e (by simpa [ne] using mem)).mono sub)
  obtain ⟨u,_,_,exec,vis,pin⟩ := Shield.repack addr slot_ s fallback xs arity ord nav resident first
    (fun z => (ne z).elim) dest count tip stream (fun e mem => bounds e (by simpa [ne] using mem)) safe
  obtain rfl := PairPage.identical run exec
  obtain ⟨z,_,_,verify,num⟩ := Shield.numeric_repack addr slot_ s fallback xs arity ord nav resident first
    (fun z => (ne z).elim) dest count tip stream (fun e mem => bounds e (by simpa [ne] using mem)) safe
  obtain rfl := PairPage.identical run verify
  obtain ⟨desc,atD,hd⟩ := head
  obtain ⟨md,rd,_⟩ := rep.receipt.head
  have retained : md 4=w :=
    (show md 4=desc 4 by simpa only [rd,atD,Option.map_some,Option.some.injEq] using high).trans hd
  exact ⟨_,ol,nl,run,ptr,
    ⟨rep,⟨_,rd,retained⟩,side,lo,hi,root,source,side_,cached.changeSlot (by simp [PageResidentMachine.item]),edge⟩,
    vis,olSize,nlSize,ms,spare_fixed fixed frame,owner,pin,num⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

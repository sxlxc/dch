module

public import DCH.Hull.ChartBucketPairSpine
import Mathlib.Tactic

/-! Create the parent of two physical pages. Both the ordinary numeric
tree and the historical routing tree are built by the existing native
repacking routine. The old archive and both children survive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open NavigationChildren (Cell Spine start cellRow)
open NavigationBuildMachine (Bounds)
open NavigationPublishSplit (Published)
open Registry.Native (fresh fresh_free addKey)
open BucketMemory.Native.Historical (Preserves)
open Incremental.ResidentBase (emptyImage)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

def program : Program := .seq 0 prepare NavigationInstall.program
abbrev Entry := Sentinels.Symbolic.RecordKeys.Item

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ} {h k : Rows 6}
variable {x y : Entry α}

def pair (x y : Entry α) : Sentinels.Symbolic.RecordKeys.Store α :=
  ⟨2,Page.link (.tip x) (.tip y)⟩

theorem packed (x y : Entry α) :
    (Sentinels.Symbolic.RecordKeys.Store.pack x [x,y] 2).ret=pair x y := by
  simp only [Sentinels.Symbolic.RecordKeys.Store.pack,Page.build,List.map_cons,List.map_nil,Page.collapse,Page.pairs]
  rfl

structure Built (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ)
    (x y : Entry α) (h k : Rows 6) (r d a : ℕ) (cs : List Cell) (ord nav : List ℕ) : Prop where
  keep : Preserves h k
  created : Published addr slot fb tag k r d a emptyImage 0 ord nav (pair x y) (start cs)
  spine : Spine k cs
  apart : ∀j∈h.keys,j∉NavigationChildren.cells cs ∧ j∉ord ∧ j∉nav ∧ j≠r ∧ j≠d ∧ j≠a
  order : Ordered h (addr x.data) (addr y.data) cs
  external : ∀j∈NavigationChildren.cells cs,j∉ord ∧ j∉nav ∧ j≠r ∧ j≠d ∧ j≠a
  ordinary : ord.length≤25
  history : nav.length≤28
  local_ : PageEditMachine.Kept (Arena.project h) (NavigationPublishSplit.available k r d a ord nav)

theorem program_runs (s : Mem) (left : Bounds addr slot fb tag (Arena.project s.heap) x)
    (right : Bounds addr slot fb tag (Arena.project s.heap) y)
    (lo : s.reg 0=.ptr (addr x.data)) (hi : s.reg 1=.ptr (addr y.data)) :
    ∃t r d a cs ord nav,program.Runs s t 41060 (s.size+60) ∧ t.reg 45=.ptr r ∧
      Built addr slot fb tag x y s.heap t.heap r d a cs ord nav := by
  obtain ⟨v,cs,prep,head,count,made⟩ := prepare_runs s left right lo hi
  obtain ⟨i,saved⟩ := made.saved
  have arity : v.reg 40=.scalar ((2:ℕ):ℝ) := by simpa using count
  have bound (z) (mem : z∈[x,y]) : Bounds addr slot fb tag (Arena.project v.heap) z := by
    rcases List.mem_cons.mp mem with rfl|mem
    · exact made.first
    · obtain rfl := List.mem_singleton.mp mem;exact made.last
  have inst := NavigationInstall.install_runs addr slot v x [x,y] 2 head arity (by simp) saved made.forest bound
  dsimp only at inst
  rw [packed] at inst
  obtain ⟨t,r,d,a,ord,nav,side,l,p,root,build,res,ptr,_,src,at_,bounds,header,hdr,ol,nl,_,same,dis,local_⟩ := inst
  have later : Preserves v.heap t.heap := fun j row rd => (same _ (Finmap.mem_of_lookup_eq_some rd)).trans rd
  have all_ := Routine.seq_runs 0 prep build
  have vs := prep.output_size
  refine ⟨t,r,d,a,cs,ord,nav,all_.mono ?_ ?_,ptr,fun j row rd => later _ _ (made.earlier j row rd),
    ⟨res,hdr,side,l,p,root,src,at_,?_,header⟩,⟨made.spine.unique,?_⟩,?_,made.order,?_,ol,nl,?_⟩
  · simp only [List.length_cons,List.length_nil,show NavigationTraversal.count (pair x y).dir=4 from rfl];norm_num
  · change max (s.size+2) (v.size+10+12*2+6*4)≤_
    omega
  · exact bounds.changeSlot (by simp [PageResidentMachine.item])
  · exact made.spine.chain.move (fun c hit => same _ (made.spine.chain.live hit))
  · intro j hj
    exact ⟨made.off _ hj,dis _ (Payload.kept made.earlier hj)⟩
  · intro j hj
    apply dis
    rw [made.extra]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj)
  · exact fun j row rd => local_ _ _ (NavigationSpliceRepack.projected made.earlier j row rd)

theorem Built.vacant {c : Config} {m : Fleet} {epoch : Epoch} {r d a cs ord nav}
    (ok : Built addr slot fb tag x y h k r d a cs ord nav)
    (old : At c h m epoch) : Enrol.Vacant c m k r a := by
  have base := ok.created.resident.base
  have rep : SecondaryHeader.At k r a emptyImage 0 := by
    apply ResidentFleet.slot_mono (v:=Enrol.start a) base
    intro j hj
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (ResidentFleet.slot_live (v:=Enrol.start a) base hj)
    exact (NavigationSpliceRepack.localKept k ord j row rd).trans rd.symm
  exact ⟨rep,fun hit => (ok.apart _ (old.joint.live hit)).2.2.2.1 rfl,
    fun hit => (ok.apart _ (old.joint.live hit)).2.2.2.2.2 rfl⟩

theorem space {c : Config} {m : Fleet} {epoch : Epoch} {n : ℕ} (old : At c h m epoch)
    (keep : Preserves h k) (size : k.keys.card≤h.keys.card+n) :
    c.space k m≤c.space h m+n := by
  have prior : c.area m⊆h.keys := old.joint.live
  have now : c.area m⊆k.keys := prior.trans (Payload.kept keep)
  change (k.keys\c.area m).card+_+_≤(h.keys\c.area m).card+_+_+n
  rw [Finset.card_sdiff_of_subset prior,Finset.card_sdiff_of_subset now]
  have := Finset.card_le_card prior
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage

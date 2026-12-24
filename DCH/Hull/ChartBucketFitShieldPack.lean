module

public import DCH.Hull.ChartBucketFitShieldCommit
public import DCH.Hull.ChartBucketSeekEnroll
import Mathlib.Tactic

/-! Reuse ordinary directory packing with an enlarged hidden set.
That set contains the complete lifetime of every secondary image.
The input stream and child bounds are proved on the restricted heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BTree.Addressed.DirectoryMachine (Stored)
open PageEditMachine (Kept Ref)
open PageCollectMachine (items Indexed)
open NavigationCommit (ParentTip core)
open NavigationRepack (Resident)
open NavigationRenewal (Source sourceRows)
open NavigationRetirement (Owned Foreign)
open NavigationSpliceRepack (localKept hide projected)
open HierarchySeekMachine (Held)
open PairPage (mask mask_lookup)
open scoped Classical
variable {α : Type} {child childSlot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {r a root d side lo hi : ℕ} {old : List ℕ} {h k : Rows 6} {A : Finset ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}

open PagePackMachine (Forest)

def marker (h : Rows 6) (d : ℕ) := (h.lookup d).map (fun w => w 2)

theorem repack (child childSlot : α→ℕ) (s : NavigationRepack.Mem) (fallback : Item α) (xs : List (Item α))
    (arity : ℕ) (ordinary history : List ℕ) {v n i w}
    (resident : Resident s.heap r d a v n ordinary history)
    (head : s.reg 17=w) (whenEmpty : xs=[] → s.reg 14=.ptr i)
    (dest : s.reg 45=.ptr r) (count : s.reg 40=.scalar (arity:ℝ))
    (saved : Ref child (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) (.tip fallback) i)
    (stream : Forest child (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) w (xs.map Page.tip))
    (bounds : ∀e∈(if xs=[] then [fallback] else xs),NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) e)
    (safe : A⊆(Arena.clearedRows s.heap ordinary).keys) :
    let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
    ∃u time peak,NavigationRepack.program.Runs s u time peak ∧ Visible child childSlot fb tag u.heap r a st A ∧
      marker u.heap d=marker s.heap d := by
  let base_ := Arena.clearedRows s.heap ordinary
  let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
  obtain ⟨page,pageRead,descPort⟩ := resident.tip.field
  obtain ⟨descriptor,term,dRead,branch,empty,termRead⟩ := resident.tip.descriptor
  obtain ⟨_,hRead,_⟩ := resident.base.header
  have dLive : d∈base_.keys := Finmap.mem_of_lookup_eq_some dRead
  have rLive : r∈base_.keys := Finmap.mem_of_lookup_eq_some pageRead
  have aLive : a∈base_.keys := Finmap.mem_of_lookup_eq_some hRead
  have navLive {j} (hit : j∈history) : j∈base_.keys := resident.nav.managed.live (List.mem_toFinset.mpr hit)
  have live : (r::d::a::More A history).toFinset⊆base_.keys := by
    intro j hit
    simp only [List.mem_toFinset,List.mem_cons,More,List.mem_append,Finset.mem_toList] at hit
    rcases hit with rfl|rfl|rfl|mem|mem
    · exact rLive
    · exact dLive
    · exact aLive
    · exact navLive mem
    · exact safe mem
  obtain ⟨t,ord,_,pack,newPtr,dest',count',numeric,_,_,_,_,frame,desc,restore⟩ :=
    NavigationPageArena.renew_runs child s fallback xs arity r d a (More A history) ordinary
      resident.receipt (alive dLive).2 ⟨page,localKept _ _ _ _ pageRead,descPort⟩ dest live saved stream head whenEmpty
  have whole : Kept (Arena.project base_) (Arena.project t.heap) := by
    intro j row rd;unfold base_ at rd;rw [←restore] at rd;exact localKept _ _ _ _ rd
  have grow (blocked : List ℕ) : Kept (core base_ r d a blocked) (core t.heap r d a blocked) := by
    rw [NavigationPageArena.flat,NavigationPageArena.flat];exact hide whole _
  have stay (j) (ne : j≠d) (mem : j∈base_.keys) : t.heap.lookup j=base_.lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (frame j row ne hit).trans hit.symm
  have base := NavigationRetirement.base_move resident.base (stay _ resident.tip.distinct.symm rLive)
    (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay j (fun eq => resident.tip.external.2.2 (eq ▸ mem)) (resident.base.state.live mem))
  have old := resident.nav.move (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay _ (fun eq => resident.tip.external.2.1 (eq ▸ mem)) (navLive mem))
  obtain ⟨_,rd,fields,_⟩ := desc descriptor dRead
  have ttip : ParentTip t.heap r d a history v :=
    ⟨⟨_,(stay _ resident.tip.distinct.symm rLive).trans pageRead,descPort⟩,
      ⟨_,term,rd,(congrFun fields 2).trans branch,(congrFun fields 3).trans empty,grow _ _ _ termRead⟩,
      resident.tip.distinct,resident.tip.external⟩
  have valid : A⊆t.heap.keys := by
    intro j mem
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (safe mem)
    have has : j∈(Arena.project (F:=4) t.heap).keys := Finmap.mem_of_lookup_eq_some (whole _ _ (LeafPage.data hit))
    rwa [Arena.project_keys] at has
  have entries (e) (mem : e∈items st.dir) :=
    (bounds e (by rwa [NavigationCanonical.pack_items] at mem)).mono (grow _)
  obtain ⟨u,_,_,run,vis,tail⟩ := commit child childSlot t st history base old resident.external dest' newPtr
    (count'.trans count) ttip numeric (NavigationCanonical.pack ..) entries valid
  have two := congrArg (Option.map (fun f : Fin 4→Word => f 0)) tail
  have eq : marker u.heap d=marker t.heap d := by
    simp only [NavigationCommit.tail,Option.map_map,Function.comp_def] at two
    exact two
  have old_ := localKept _ _ _ _ dRead
  refine ⟨u,_,_,Routine.seq_runs 0 pack run,vis,eq.trans ?_⟩
  simp only [marker,old_,rd,Option.map_some,Option.some.injEq]
  exact congrFun fields 2
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield

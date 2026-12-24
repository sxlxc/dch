module

public import DCH.Hull.ChartBucketCarryFit
import Mathlib.Tactic

/-! A full higher page emits one physical event, both new descriptors,
and a pair of historical tip receipts suitable for the next page. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open NavigationOverflow (sequence newCells)
variable {c : Config} {fb : Row} {h : Rows 6} {r d e : ℕ} {st : Block} {p : Focus} {a : Layout}
    {left right : List Cell} {at_ : Cell} {l b : Element} {s : Split.Log.Mem}
    {page : ℕ→ℕ} {xs : List Sentinels.Symbolic.Event}

theorem parts (full : 2*degree c.exponent≤st.arity)
    {lhs rhs : Block} (eq : (st.repair (degree c.exponent) p (.two l b)).ret=.two lhs rhs) :
    NavigationTraversal.count lhs.dir+NavigationTraversal.count rhs.dir≤3*(sequence p l b).length+2 := by
  rw [NavigationRepairFocus.overflow _ _ _ _ _ full] at eq
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
  have x := pack_size l ((sequence p l b).take (degree c.exponent)) (degree c.exponent)
  have y := pack_size b ((sequence p l b).drop (degree c.exponent)) (st.arity+1-degree c.exponent)
  have len := congrArg List.length (List.take_append_drop (degree c.exponent) (sequence p l b))
  rw [List.length_append] at len
  unfold NavigationOverflow.sequence at *
  omega

theorem split_runs (v : Stage c fb s r d e st p a left at_ right l b h)
    (full : 2*degree c.exponent≤st.arity) (pos : 0<degree c.exponent)
    (ev : Sentinels.Symbolic.Event) (ends : Split.Log.Ends c.tag ev (st.repair (degree c.exponent) p (.two l b)).ret)
    (old : page ev.old=r) (ne : ev.old≠ev.sibling)
    (new_ : ∀e∈xs,∀j∈[e.old,e.sibling,e.parent],j≠ev.sibling)
    (raw : Split.Log.Raw page c.tag h fb (s.reg 57) (.ptr r) xs) :
    ∃t q fresh lhs rhs,Split.Log.overflow.Runs s t (work st.arity) (s.size+space st.arity) ∧
      (st.repair (degree c.exponent) p (.two l b)).ret=.two lhs rhs ∧
      t.reg 1=.ptr a.descriptor ∧ t.reg 2=.ptr fresh ∧
      Tip fb c.tag (Arena.project t.heap) a.descriptor (PageResidentMachine.item r lhs.dir) ∧
      Tip fb c.tag (Arena.project t.heap) fresh (PageResidentMachine.item q rhs.dir) ∧
      Kept (Arena.project h) (Arena.project t.heap) ∧
      Split.Log.Raw (Function.update page ev.sibling q) c.tag t.heap fb (t.reg 57)
        (.ptr (Function.update page ev.sibling q ev.parent)) (ev::xs) ∧
      ∃g header image n ol nl or_ nr,
        NavigationOverflow.Split id (slot (core a r s.heap left at_ right)) fb c.tag t.heap r a.descriptor
          a.header q fresh header image n ol nl or_ nr lhs rhs (newCells left at_ right d e g) (degree c.exponent) := by
  obtain ⟨image,n,input⟩ := v.native pos full
  obtain ⟨t,g,q,fresh,header,ol,nl,or_,nr,lhs,rhs,eq,run,ld,rd,_,_,pages,_,_,_,_,_,keep,log⟩ :=
    Split.Log.overflow_runs s input ev ends old ne new_ raw v.preserved
  have bounds := parts full eq
  have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (sequence p l b))
  rw [List.length_append] at sum
  have len := v.length
  obtain ⟨width,depth⟩ := v.table.bounded
  have pre := v.pre
  refine ⟨t,q,fresh,lhs,rhs,run.mono ?_ ?_,eq,ld,rd,ofPublished pages.left,ofPublished pages.right,
    fun i row hit => keep _ _ (v.preserved i row hit),log,g,header,image,n,ol,nl,or_,nr,pages⟩
  · unfold work NavigationPublishSplit.work
    omega
  · unfold space NavigationPublishSplit.footprint
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry

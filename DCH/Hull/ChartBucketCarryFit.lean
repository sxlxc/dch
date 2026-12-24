module

public import DCH.Hull.ChartBucketCarryStage
import Mathlib.Tactic

/-! The last split fits within an existing higher page. Publish its
descriptor, preserve the lower event log and remember the live parent
address for the first step of the eventual cascade. -/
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

theorem fit_runs (v : Stage c fb s r d e st p a left at_ right l b h)
    (room : st.arity<2*degree c.exponent)
    (raw : Split.Log.Raw page c.tag h fb (s.reg 57) (.ptr r) xs) :
    ∃t out,fit.Runs s t (work st.arity) (s.size+space st.arity) ∧
      (st.repair (degree c.exponent) p (.two l b)).ret=.one out ∧
      t.reg 45=.ptr r ∧ Tip fb c.tag (Arena.project t.heap) a.descriptor (PageResidentMachine.item r out.dir) ∧
      Kept (Arena.project h) (Arena.project t.heap) ∧ Split.Log.Raw page c.tag t.heap fb (t.reg 57) (t.reg 45) xs ∧
      ∃image n ord nav cs,Spine t.heap cs ∧
        Published id (slot (core a r s.heap left at_ right)) fb c.tag t.heap r a.descriptor a.header
          image n ord nav out (NavigationChildren.start cs) := by
  let es := sequence p l b
  let out : Block := (Sentinels.Symbolic.RecordKeys.Store.pack l es (st.arity+1)).ret
  have len : es.length=st.arity+1 := v.length
  have ne : es≠[] := by intro eq;rw [eq,List.length_nil] at len;omega
  obtain ⟨image,n,res⟩ := v.table.resident
  have chain := v.table.spine
  have head := v.table.head
  rw [v.table.cut] at chain head res
  have target := v.args.cursor
  have before := v.table.distinct
  rw [v.table.descriptor] at target before
  let src := s.base (R:=47) (K:=16)
  obtain ⟨u,g,ord,nav,side,lo,hi,root,run,ptr,_,spine,first,resident,source,side_,bound,link,_,_,_,same⟩ :=
    NavigationSpliceRepack.splice_repack_runs id (slot (core a r s.heap left at_ right)) id (fun _ : ℕ => 0)
      src r l es (st.arity+1) left at_ right d e a.ordinary a.history res chain before head v.args.page
      target v.args.left v.args.right v.args.arity ne v.one v.refs v.bounds
  let t := u.extend (s.extra (R:=47) (K:=16))
  have full := NavigationSpliceRepack.program.bank_runs (s.extra (R:=47) (K:=16)) run
  unfold src at full;rw [Store.extend_base] at full
  let cs := newCells left at_ right d e g
  have lifted := NavigationSpliceRepack.localKept u.heap (NavigationChildren.cells cs)
  have pub : Published id (slot (core a r s.heap left at_ right)) fb c.tag t.heap r a.descriptor a.header
      image n ord nav out (NavigationChildren.start cs) :=
    ⟨NavigationSpliceRepack.lift resident lifted,first,side,lo,hi,root,source,side_,
      bound.changeSlot (by simp [PageResidentMachine.item]),link⟩
  have eq : available (externalHeap u.heap cs) r a.descriptor a.header ord nav=core a r s.heap left at_ right := same
  have keep : Kept (Arena.project h) (Arena.project t.heap) := by
    have old := v.preserved
    rw [←eq] at old
    have k := NavigationPublishSplit.available_kept (externalHeap u.heap cs) r a.descriptor a.header ord nav
    exact fun i row rd => NavigationSpliceRepack.projected lifted _ _ (k _ _ (old i row rd))
  have point : t.reg 45=.ptr r := by
    change t.reg (Fin.castAdd 16 45)=_
    simp only [t,Store.extend,Fin.addCases_left];exact ptr
  refine ⟨t,out,full.mono ?_ ?_,NavigationRepairFocus.fits _ _ _ _ _ room,point,ofPublished pub,
    keep,?_,image,n,ord,nav,cs,spine,pub⟩
  · have cost := pack_size l es (st.arity+1)
    obtain ⟨width,depth⟩ := v.table.bounded
    have pre := v.pre
    unfold work
    omega
  · have cost := pack_size l es (st.arity+1)
    rw [show (s.base (R:=47) (K:=16)).size=s.size from rfl]
    unfold space
    omega
  · have log : t.reg 57=s.reg 57 := by
      change t.reg (Fin.natAdd 47 10)=_
      simp only [t,Store.extend,Fin.addCases_right];rfl
    rw [point,log]
    exact raw.project keep

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry

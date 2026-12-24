module

public import DCH.Merger.Machine.ScanPivotDynamicInventoried
import Mathlib.Tactic

/-! Unrestricted reverse restoration, including each kind of open margin. The source receipt, the two corrections, the aligned ledger and all post-state descriptors refer to the same call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary
variable {g : List Descriptor} {j : ℕ}

def Assembled (t : ContactTrace v p L) (lo hi : Point) (reuse : Point → Option ℕ)
    (g g' : List Descriptor) (k : ℕ) :=
  let view_ := t.start.post.view
  let ans := v.finish (v.loc p) L reuse (t.result lo hi)
  ∃patch bs core n u l r a b left right drop_ result m,
    Cached v (v.loc p) p L reuse patch ∧ Central t reuse bs core n u ∧
    Around v ans (v.loc p) view_ reuse patch l r bs t.scans.built left right core result m ∧
    g=a++(left++(drop_++(right++b))) ∧ g'=a++(result++b) ∧ k=34+n+m+6

theorem assembled (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid) (run : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (written : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store
      v.fixed.tags t.entry.guide.contacts v.fixed.ports)
    (held : Deep v g j) :
    ∃g' k j',Assembled t lo hi reuse g g' k ∧ Deep t.next g' j' ∧
      k+j'≤j+170*L.length+170+20068*t.scans.reverse := by
  obtain ⟨fr⟩ := phase.repair.fringe
  obtain ⟨bs,core,n,u,amount,actual,middle,output,cost⟩ :=
    inventoried prior legal gone step after run phase
  obtain ⟨_,_,_,_,_,_,_,_,_,_,located,_⟩ := phase.scans.visits
  obtain ⟨l,r,head,body,tail,order,low,high,⟨pre,post,out,one,two⟩,plan⟩ :=
    situated fr located output
  obtain ⟨left_,right_,edit⟩ := step.candidates prior legal gone
  obtain ⟨patch,cached_,matches_⟩ := replay_cache prior after edit
  have frame : AddressFrame v t.start.post.view.old t.next := by
    rw [t.start.post.old]
    exact frame_of_edit edit prior after
  have env : LocalUpdate v (v.finish (v.loc p) L reuse (t.result lo hi)) (v.loc p)
      t.start.post.view lo hi reuse patch := by
    refine ⟨fr.edit,fr.left,fr.right,prior,after,?_,?_,frame⟩
    · rw [t.start.post.old,t.start.post.fresh]
      exact ⟨_,_,edit⟩
    · rw [t.start.post.old]
      exact matches_
  unfold Deep at held
  rw [rear_rows] at held
  change Certified v.source.heap (layout v d) t.entry.slab.prevTab
    (flattened t.entry.slab.rev.blocks) g j at held
  rw [flattened,order,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append] at held
  obtain ⟨a,_,first,_,oldL,res₁,rfl,rfl⟩ := held.detach
  obtain ⟨h,_,_,_,armL,res₂,rfl,rfl⟩ := res₁.detach
  obtain ⟨drop_,_,_,_,_,res₃,rfl,rfl⟩ := res₂.detach
  obtain ⟨t',b,_,last,armR,oldR,rfl,rfl⟩ := res₃.detach
  obtain ⟨result,m,rest,built,live,price⟩ := around env armL armR middle plan
  have left : Certified t.next.source.heap (layout t.next d) t.next.other (flattened pre) a first := by
    refine ⟨blocks (before:=head) frame after fr.edit fr.left fr.right ?_ one oldL.stored,?_⟩
    · intro x mem
      exact ⟨false,x.cells.order.trans (low _ mem),low _ mem⟩
    · have rel := (flat_keys pre).trans ((ReversePatch.keep one).trans (flat_keys head).symm)
      exact (congrArg (fun x => List.Forall₂ Stamp x a) rel).mpr oldL.tags
  have right : Certified t.next.source.heap (layout t.next d) t.next.other (flattened post) b last := by
    refine ⟨blocks (before:=tail) frame after fr.edit fr.left fr.right ?_ two oldR.stored,?_⟩
    · intro x mem
      exact ⟨true,high _ mem,(high _ mem).trans x.cells.order⟩
    · have rel := (flat_keys post).trans ((ReversePatch.keep two).trans (flat_keys tail).symm)
      exact (congrArg (fun x => List.Forall₂ Stamp x b) rel).mpr oldR.tags
  have all := left.attach (live.attach right)
  refine ⟨a++(result++b),34+n+m+6,first+(rest+last),
    ⟨patch,bs,core,n,u,l,r,a,b,h,t',drop_,result,m,cached_,actual,built,rfl,rfl,rfl⟩,?_,?_⟩
  · have eq : (flattened pre++(flattened t.scans.built++flattened post)).map Key =
        (flattened t.write.archive.rev.blocks).map Key := by
      rw [List.map_append,List.map_append,flat_keys,flat_keys,flat_keys,flat_keys]
      rw [written.aligned.same.reverse,out,flat_append,flat_append]
    unfold Deep
    rw [rear_rows]
    exact ⟨fixed (Junction.stored after).2 eq all.stored,eq ▸ all.tags⟩
  · rw [t.start.post.fresh] at price
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

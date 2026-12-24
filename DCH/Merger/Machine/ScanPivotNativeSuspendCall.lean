module

public import DCH.Merger.Machine.ScanPivotNativeSuspendHeaders
import Mathlib.Tactic

/-! The arena variant of the borrowed packet edit retains the source and locator rows, while retiring both from the logical merger. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point

namespace ArenaEdit

def editFragment (d : Bool) := ((Discovery.disjointProgram d).seq (spliceF d)).seq (saveGuards d)
def edit (d : Bool) : Routine 10 9 := ⟨_,(editFragment d).first,(editFragment d).code⟩

def program (d : Bool) : Routine 10 9 := .seq 0 clone (edit d)

theorem patch (data : Native.OpenInput a m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (blank : ∀q∈xs,FingerTree.Code.read m.heap q.addr 5=some .nil)
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) :
    ∃ w n u v ids old pre post,(edit d).Runs ⟨m.regs,m.heap⟩ ⟨w.regs,v.heap⟩ (29*L.length+71) (m.heap.keys.card+L.length) ∧
      ∃st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt,
        old.point=p ∧ Saved v old (locate es p) w ∧ w.heap.keys.card+2=m.heap.keys.card+xs.length ∧
        Staged w st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain rfl := data.source.symm
  have absent := Discovery.packet_absent data.ready.legal legal gone dis
  obtain ⟨n,u,v,ids,old,pre,post,early,rem⟩ := splice_exclusive data legal gone blank absent
  obtain rfl := rem.point
  have st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt :=
    ⟨⟨data,rem.split,legal,gone,rem.registered.output⟩,rem.spliced,rem.heap,rem.root,rem.clear⟩
  obtain ⟨w,final,ret,stage⟩ := suspend st away privacy
  rw [List.length_map]
  exact ⟨w,n,u,v,ids,old,pre,post,
    ⟨(editFragment d).last,(editFragment d).halt,(Fragment.join early final).weaken (by omega)
      (max_le (max_le le_rfl early.last_size) early.last_size)⟩,st,rfl,ret,resident_size st ret dis,stage⟩

theorem call (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (arg : s.reg 0=.ptr (locate es p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (bases : BasesFrom D A B) (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃ w pre old post xs loc,(program d).Runs s ⟨w.regs,w.heap⟩ (37*L.length+76) (s.size+2*L.length) ∧
      w.heap.keys.card=a.heap.keys.card+2*L.length ∧
      (∀b,Base a.heap b → Base w.heap b) ∧ HeaderFields a.heap w.heap dir l r ∧
      Updated D d a w I dir l r A B es p L pre old post xs loc := by
  obtain ⟨t,xs,copy,data,base,blank,size⟩ := receive ready same arg root packet d
  have privacy (c) (hc : c∈xs) : c.base∉[dir,l,r] := by
    rw [base c hc]
    exact private_ _ (data.source ▸ List.mem_map_of_mem (f:=Cell.point) hc)
  obtain ⟨w,n,u,v,ids,old,pre,post,run,st,rfl,ret,count,staged⟩ :=
    patch data legal gone away dis blank privacy
  obtain rfl := data.source.symm
  obtain ⟨srcL,srcR⟩ := ret.neighbors st
  obtain ⟨pubL,pubR⟩ := ret.public st
  have ext := restored ret
  refine ⟨⟨w.regs,v.heap⟩,pre,old,post,xs,st.model.loc,(Routine.seq_runs 0 copy run).mono (by omega) ?_,
    ?_,fun _ => coordinates (v:=v) st dis,edit_headers (v:=v) st,st.model.split,rfl,rfl,staged.extends ext,?_,fun _ h => st.model.loc_old h,?_,data.fresh,
    ret.handle_,ret.zero,srcL,srcR,pubL,pubR,fun q h ne => ?_,?_⟩
  · change max (s.size+_) (t.size+_)≤_
    omega
  · change w.heap.keys.card+2=t.size+xs.length at count
    change v.heap.keys.card=_
    rw [←ret.count st,count,size,Store.size,same,List.length_map]
    omega
  · intro c hc
    rcases st.model.new_or_old hc with h|h
    · exact base _ h
    · exact bases _ h
  · intro c hc
    rw [st.model.loc_new hc]
    exact fun h => st.model.run.fresh c hc (unshared st dis _ hc)
      (Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (by
        obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp h))
        exact Option.isSome_iff_exists.mpr ⟨row,st.model.input.ext _ _ lk⟩)))


  · have eq := ret.handles st dis (q:=q) (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp)) ne
    intro f hf
    have hit := eq f hf
    obtain ⟨⟨_,hb⟩,_,_,_⟩ := staged.refs q (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp))
    have present := Retained.read_live hb.primary
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp present
    change FingerTree.Code.read v.heap _ _=_
    rw [←hit]
    simp only [FingerTree.Code.read,ext _ _ rd,rd]
  · intro i hi off
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (ext _ _ ((ret.frame st hi off).trans rd)).trans rd.symm

end ArenaEdit

end DCH.JoinDelete.Physical.ForkPath.Borrowed

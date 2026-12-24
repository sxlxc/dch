module

public import DCH.Merger.Machine.ScanPivotNativeFrame
import Mathlib.Tactic

/-! A legal disjoint edit runs with the source locator and the borrowed packet as its only arguments apart from the directory. Both guard pairs survive. -/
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


def editFragment (d : Bool) := ((Discovery.disjointProgram d).seq (spliceF d)).seq (release d)
def edit (d : Bool) : Routine 10 9 := ⟨_,(editFragment d).first,(editFragment d).code⟩

theorem unshared (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (dis : Disjoint st.model.next.left.toFinset st.model.next.right.toFinset) :
    ∀q∈xs,oldAt I es (cells (!d) A B) q=none := by
  have ready := st.model.input.ready
  have absent := Discovery.packet_absent ready.legal st.model.legal st.model.gone dis
  intro q hq
  cases e : oldAt I es (cells (!d) A B) q with
  | none => rfl
  | some o =>
    obtain ⟨mem,eq,_,_⟩ := oldAt_some e
    have opp : o.cell.point∈I.side (!d) := by rw [←ready.side_points]; exact List.mem_map_of_mem mem
    exact False.elim (absent q hq (eq ▸ opp))

theorem resident_size (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w)
    (dis : Disjoint st.model.next.left.toFinset st.model.next.right.toFinset) :
    w.heap.keys.card+2=m.heap.keys.card+xs.length := by
  let src := oldAt I es (cells (!d) A B)
  have flat (ys : List Cell) (no : ∀q∈ys,src q=none) : newCount src ys=ys.length := by
    induction ys with
    | nil => rfl
    | cons q qs ih =>
      change Register.count (src q)+newCount src qs=qs.length+1
      rw [no q List.mem_cons_self,ih (fun v h => no v (.tail _ h))]
      simp [Register.count,Nat.add_comm]
  rw [ret.count st,st.splice.keys,st.model.run.size,flat _ (unshared st dis)]

theorem patch (data : Native.OpenInput a m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (blank : ∀q∈xs,FingerTree.Code.read m.heap q.addr 5=some .nil)
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) :
    ∃ w n u v ids old pre post,(edit d).Runs ⟨m.regs,m.heap⟩ ⟨w.regs,w.heap⟩ (29*L.length+71) (m.heap.keys.card+L.length) ∧
      ∃st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt,
        old.point=p ∧ Saved v old (locate es p) w ∧ w.heap.keys.card+2=m.heap.keys.card+xs.length ∧
        Staged w st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain rfl := data.source.symm
  have absent := Discovery.packet_absent data.ready.legal legal gone dis
  obtain ⟨n,u,v,ids,old,pre,post,early,rem⟩ := splice_exclusive data legal gone blank absent
  obtain rfl := rem.point
  have st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt :=
    ⟨⟨data,rem.split,legal,gone,rem.registered.output⟩,rem.spliced,rem.heap,rem.root,rem.clear⟩
  obtain ⟨w,final,ret,stage⟩ := retire st away privacy
  rw [List.length_map]
  exact ⟨w,n,u,v,ids,old,pre,post,
    ⟨(editFragment d).last,(editFragment d).halt,(Fragment.join early final).weaken (by omega)
      (max_le (max_le le_rfl early.last_size) early.last_size)⟩,st,rfl,ret,resident_size st ret dis,stage⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed

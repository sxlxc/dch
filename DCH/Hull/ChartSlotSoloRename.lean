module

public import DCH.Hull.ChartSlotSoloEntry
import Mathlib.Tactic

/-! The physical compiler may rename allocated output rows. Old coordinates, source rows and existing handles retain their original names in the returned representation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

open Merger.Physical.SharedHandle.Retained (read_live)
variable {g : Names} {slot : ℕ}

theorem Model.active (old : q.Ready H) (mem : p∈q.after_) : q.loc p∈H.keys := by
  rw [←q.others old] at mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,he,_,_,id_⟩ := Model.indexed old hx
  rw [id_];exact read_live (old.refs e (Model.kept.mp he).1).2.2.1

theorem Edited.rename (edit : Edited q H J) (old : q.Ready H) (closed : Lift.Closed H)
    (emb : Embeds g ∅ J K) (held : ∀i∈H.keys,g i=i) : Edited q H K := by
  have root := held _ (read_live (q.cut old).forward.1)
  refine ⟨⟨fun i hi => (held i hi) ▸ emb.member (edit.live hi),?_⟩,?_,?_,?_⟩
  · intro i hi f away off
    obtain ⟨r,hit⟩ := Finmap.mem_iff.mp hi
    have fromH : FingerTree.Code.read H i f=some (r f) := by simp [FingerTree.Code.read,hit]
    have actual := Lift.renamed_read emb ((edit.same _ hi f away off).trans fromH)
    have word_ : word g (r f)=r f := by
      cases eq : r f with
      | ptr j => exact congrArg Word.ptr (held j (closed _ _ hit f j eq))
      | nil | scalar => rfl
    rw [held i hi,word_] at actual
    exact actual.trans fromH.symm
  · have h := Lift.renamed_read emb edit.front
    rw [root] at h;exact h
  · have h := Lift.renamed_read emb edit.back
    rw [root] at h;exact h
  · intro p hp
    have h := Lift.renamed_read emb (edit.marked p hp)
    rw [word,held _ (Model.active old hp)] at h
    exact h

theorem Returned.rename (r : Returned q d H J node w) (old : q.Ready H)
    (entry : Entry q d H node slot) (closed : Lift.Closed H)
    (emb : Embeds g ∅ J K) (held : ∀i∈H.keys,g i=i) :
    Returned q d H K node (word g w) := by
  have post := r.heap.rename old closed emb held
  have parent := held _ (read_live entry.edge)
  have built : Built q d H K node q.revealed (word g w) := by
    obtain ⟨xs,head,chain,points,unique,links,children⟩ := r.output.contents
    refine ⟨xs.map (Lift.moved g),?_,Lift.renamed_chain emb chain,?_,?_,?_,?_⟩
    · rw [head];cases xs <;> rfl
    · rw [List.map_map];exact points
    · have eq : (xs.map (Lift.moved g)).map Cell.addr=(xs.map Cell.addr).map g := by
        rw [List.map_map,List.map_map];rfl
      rw [eq];exact unique.map g.injective
    · intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      obtain ⟨off,stable,top,handle,j,below,ptr⟩ := links x hx
      have mem : x.point∈q.revealed := points ▸ List.mem_map_of_mem hx
      have vis : x.point∈q.after_ := (List.mem_filter.mp mem).1
      have name := held _ (Model.active old vis)
      have base : g x.base=x.base := by
        rw [←entry.hull] at vis
        obtain ⟨y,hy,pt⟩ := List.mem_map.mp vis
        obtain ⟨u,rd,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload entry.child.cells hy).2
        rw [stable,←pt,←entry.bases y hy];exact held _ (Finmap.mem_of_lookup_eq_some rd)
      refine ⟨?_,base.trans stable,?_,?_,g j,Lift.renamed_read emb below,Lift.renamed_read emb ptr⟩
      · intro h
        have eq : g x.addr=x.addr := g.injective (held _ h)
        exact off (eq ▸ h)
      · have h := Lift.renamed_read emb top;rw [word,parent] at h;exact h
      · have h := Lift.renamed_read emb handle;rw [word,name] at h;exact h
    · intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      obtain ⟨y,⟨node,Y,ptr,th,mem⟩,point,link⟩ := children x hx
      have fixed := held y.addr (th.cells.live _ (List.mem_map_of_mem mem))
      have moved := Lift.renamed_read emb link
      rw [word,fixed] at moved
      exact ⟨y,⟨_,_,ptr,th,mem⟩,point,moved⟩
  refine ⟨post,Model.successor old post,r.stable,built,?_⟩
  rw [q.report];exact built.packet

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

module

public import DCH.Hull.ChartSlotGroveExternal
import Mathlib.Tactic

/-! The three boundary edits and both traversals preserve all scalar point bases, including those referenced by dormant pairs. -/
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

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}


theorem coord_body (v : Cell) (base : Merger.Physical.Base H v)
    (old : q.Ready H) (post : Frame q H K) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read K v.base f=FingerTree.Code.read H v.base f := by
  obtain ⟨r,rd,_,yy⟩ := base
  have off : v.base≠q.clear := by
    intro eq
    have hd := Wire.thread_head (q.cut old)
    have h : FingerTree.Code.read H v.base 1=some (.scalar v.point.2) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,yy⟩
    rw [Wire.word] at hd
    rw [eq,hd] at h
    cases hx : q.erased <;> rw [hx] at h <;> cases h
  intro f hf
  exact post.same _ (Finmap.mem_of_lookup_eq_some rd) f (.inl off) (.inr (by omega))

theorem Second.coord (snd : Second outside ok b U V W P Q L R z zs)
    {v : Cell} (base : Merger.Physical.Base K v) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read W v.base f=FingerTree.Code.read K v.base f := by
  obtain ⟨_,sent⟩ := res.issued.old
  have one := sent.payload base
  have prior := Merger.Physical.SharedHandle.base_copy base one
  have two := coord_body v prior (initial res.issued outside) res.result.heap.toFrame
  have before := Merger.Physical.SharedHandle.base_copy prior two
  have off : v.base∉Upper.scope child (pre++y::post) := by
    obtain ⟨row,rd,xx,yy⟩ := before
    have chain := (res.level outside).1.chain
    rw [ok.split_] at chain
    intro hit
    rcases List.mem_cons.mp hit with head|mem
    · have hd := Wire.thread_head chain
      rw [Wire.word,←head,FingerTree.Code.read,rd,Option.map_some,yy] at hd
      cases pre <;> cases hd
    · obtain ⟨u,hu,addr⟩ := List.mem_map.mp mem
      have field := (Merger.Physical.SourceSplice.Chain.hasPayload chain.cells hu).1
      rw [addr,FingerTree.Code.read,rd,Option.map_some,xx] at field
      cases field
  have fresh : v.base∉xs.map Cell.addr := by
    intro hit
    obtain ⟨u,hu,addr⟩ := List.mem_map.mp hit
    exact ok.fresh u hu (addr.symm ▸ Finmap.mem_of_lookup_eq_some prior.choose_spec.1)
  have three : ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read M v.base f=FingerTree.Code.read G v.base f :=
    fun f _ => ok.patch.away _ off fresh f
  have four := snd.body.coordinates (Merger.Physical.SharedHandle.base_copy before three)
  intro f hf
  exact (four f hf).trans ((three f hf).trans ((two f hf).trans (one f hf)))

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

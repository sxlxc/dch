module

public import DCH.Merger.Machine.Rebase
import Mathlib.Tactic

/-! The stable source shell remains at its old position after updating
its caller base and collecting the transient insertion shell. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Rebase
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def withBase (q x : Cell) : Cell := ⟨q.addr,x.base,q.point⟩

theorem after_field {h : Storage} {q x : Cell} (old : HasPayload h q) (fresh : HasPayload h x)
    (same : x.point=q.point) :
    let h' := setField h q.addr 0 (.ptr x.base)
    HasPayload h' (withBase q x) ∧
      (∀ z : Cell, HasPayload h z → z.addr≠q.addr → HasPayload h' z) := by
  obtain ⟨r,lk,_⟩ := fetch old.1
  have live : q.addr∈h.keys := Finmap.mem_of_lookup_eq_some lk
  have base (z : Cell) (ok : Base h z) : Base (setField h q.addr 0 (.ptr x.base)) z := by
    obtain ⟨b,lb,ax,ay⟩ := ok
    exact ⟨b,by simp [setField,lk,lb,Finmap.lookup_insert_of_ne,base_not_shell (show Base h z from ⟨b,lb,ax,ay⟩) old],ax,ay⟩
  have xBase := base x fresh.2
  refine ⟨⟨by simp [withBase,set_read live],?_⟩,fun z hz apart => ⟨by simpa [set_read live,apart] using hz.1,base z hz.2⟩⟩
  simpa [withBase,Base,same] using xBase

theorem retained {h : Storage} {q x : Cell} {root : ℕ} {pre post : List Cell} (src : Thread h root (pre++q::post))
    (fresh : HasPayload h x) (same : x.point=q.point) (sep : x.addr∉root::(pre++q::post).map Cell.addr)
    (uniq : ((pre++q::post).map Cell.point).Nodup) (protect : Option ℕ) :
    Thread (renew h q x protect) root (pre++withBase q x::post) := by
  let xs := pre++q::post
  let ys := pre++withBase q x::post
  have oldIn : q∈xs := List.mem_append_right _ List.mem_cons_self
  have old := Chain.hasPayload src.cells oldIn
  obtain ⟨r,lk,_⟩ := fetch old.1
  have live : q.addr∈h.keys := Finmap.mem_of_lookup_eq_some lk
  let k := setField h q.addr 0 (.ptr x.base)
  have «addr» : ys.map Cell.addr=xs.map Cell.addr := by simp [ys,xs,withBase]
  have diff (z : Cell) (hz : z∈pre ∨ z∈post) : z.point≠q.point := by
    simp only [List.map_append,List.map_cons] at uniq
    rcases hz with a|b
    · exact (List.nodup_append.mp uniq).2.2 z.point (List.mem_map_of_mem a) q.point List.mem_cons_self
    · exact fun eq => (List.nodup_cons.mp (List.nodup_append.mp uniq).2.1).1 (eq ▸ List.mem_map_of_mem (f:=Cell.point) b)
  have prior (z : Cell) (hz : z∈pre ∨ z∈post) : HasPayload h z :=
    Chain.hasPayload src.cells (hz.elim (List.mem_append_left _) (fun v => List.mem_append_right _ (.tail _ v)))
  obtain ⟨first,rest⟩ := after_field old fresh same
  have f : Links k 1 (root::ys.map Cell.addr) .nil := by rw [«addr»]; exact src.forward.copy (fun _ _ => by simp [k,set_read live])
  have b : Links k 8 (root::(ys.map Cell.addr).reverse) .nil := by rw [«addr»]; exact src.backward.copy (fun _ _ => by simp [k,set_read live])
  have split_ (z : Cell) (hz : z∈ys) : z=withBase q x ∨ z∈pre ∨ z∈post := by simpa [ys,or_assoc,or_left_comm] using hz
  have payload (z : Cell) (hz : z∈ys) : HasPayload k z := by
    rcases split_ z hz with rfl|hz
    · exact first
    · exact rest _ (prior _ hz) (fun eq => diff _ hz (shell_same (prior _ hz) old eq))
  have mid : Thread k root ys := ⟨f,b,«addr» ▸ src.unique,build_chain _ f.2 payload⟩
  have no : x.addr≠root ∧ x.addr∉xs.map Cell.addr := by simpa [xs] using sep
  have freed := mid.erase x.addr no.1.symm (fun z hz eq => no.2 («addr» ▸ (eq ▸ List.mem_map_of_mem (f:=Cell.addr) hz)))
    (fun z hz => by
      rcases split_ z hz with rfl|hz
      · exact base_not_shell fresh.2 fresh
      · exact base_not_shell (prior _ hz).2 fresh)
  change Thread (if keepBase q x protect then k.erase x.addr else (k.erase x.addr).erase q.base) root ys
  split
  · exact freed
  · rename_i free
    apply freed.erase q.base (base_not_header old.2 src).symm
    · intro z hz
      rcases split_ z hz with rfl|hz
      · exact (base_not_shell old.2 old).symm
      · exact (base_not_shell old.2 (prior _ hz)).symm
    · intro z hz
      rcases split_ z hz with rfl|hz
      · exact fun eq => free (.inl eq.symm)
      · exact fun eq => diff _ hz (base_same (prior _ hz).2 old.2 eq)

end DCH.Merger.Physical.Rebase

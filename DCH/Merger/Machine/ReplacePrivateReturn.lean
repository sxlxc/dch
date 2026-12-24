module

public import DCH.Merger.Machine.ReplaceRoomRenewal

/-! Publishing the ordered report preserves the certificate rooms attached to
every surviving source handle, including coordinates outside the report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture Rooms
open scoped Classical

theorem publish_rooms {h k : Storage} {J : Inputs} {loc : Point→ℕ} {A B : List Cell} {room : Point→Bool→ℕ}
    {pre arc tail_ : List Point} {dir l r : ℕ} (before : EmptyIndex h loc A B room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉activeRows dir l r A B loc)
    (chain : J.visible=pre++arc++tail_) (patch : k=applyEdits h (stitch (pre.getLast?.map loc) (tail_.head?.map loc) (arc.map loc)))
    {regs : Fin 10→Word} (ready : Indexed ⟨regs,k⟩ J dir l r A B loc) :
    EmptyIndex k loc A B room ∧ PrivateTable k J loc A B room := by
  obtain ⟨es,src,agree⟩ := ready.table
  have belongs {q : Point} (hq : q∈J.visible) : q∈(A++B).map Cell.point := by
    obtain ⟨d,hd⟩ := Retained.visible_owned J hq
    cases d <;> rw [List.map_append]
    · exact List.mem_append_left _ (ready.left ▸ hd)
    · exact List.mem_append_right _ (ready.right ▸ hd)
  have keys (q) (hq : q∈J.visible) : loc q∈activeRows dir l r A B loc :=
    active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (belongs hq)))))
  have fields (q) (hq : q∈(A++B).map Cell.point) (g) (f) : read k (room q g) f=read h (room q g) f := by
    let i := room q g
    have off (v) (hv : v∈J.visible) : loc v≠i := fun eq => private_ q hq g (show i∈activeRows dir l r A B loc by rw [←eq];exact keys v hv)
    have body : i∉arc.map loc := by rintro hit;obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit;exact off v (chain ▸ List.mem_append_left _ (List.mem_append_right _ hv)) eq
    have left : i∉(pre.getLast?.map loc).toList := by
      rintro hin;obtain ⟨v,hv,eq⟩ := Option.mem_map.mp (Option.mem_toList.mp hin)
      exact off v (chain ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hv))) eq
    have right : i∉(tail_.head?.map loc).toList := by
      rintro hin;obtain ⟨v,hv,eq⟩ := Option.mem_map.mp (Option.mem_toList.mp hin)
      exact off v (chain ▸ List.mem_append_right _ (List.mem_of_mem_head? hv)) eq
    rw [patch];exact stitch_frame _ _ _ _ i f (fun _ hit => (List.mem_append.mp hit).elim body right)
      (fun _ hit => (List.mem_append.mp hit).elim left body) (fun _ => body)
  refine ⟨⟨?_,fun q hq f ne => (fields q hq true f).trans (before.fields q hq f ne),
    fun q hq f hf => (fields q hq false f).trans (before.incoming q hq f hf),before.unique⟩,
    dir,l,r,es,regs,src,agree,fun q hq f mem => private_ q hq f (footprint_in_active src agree mem)⟩
  intro q hq
  let saved := before.slots q hq
  have link : read k (loc q) 7=read h (loc q) 7 := by
    rw [patch];exact stitch_frame _ _ _ _ _ _ (by intro bad;contradiction) (by intro bad;contradiction) (by intro bad;contradiction)
  exact ⟨link.trans saved.first,(fields q hq true 3).trans saved.second,fun g _ => (fields q hq g 0).trans (saved.empty g rfl),fun _ _ h => by contradiction⟩

end DCH.Merger.Physical.PaperReplace

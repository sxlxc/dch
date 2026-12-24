module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Slab
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Split)
open PhysMergerFinal.BackChain
open scoped Classical

/-- The owned rows of a prepared slab. Retired and scratch cells must remain
present. The payload subheap records the rows needed from the persistent base. -/
structure Footprint (p : Plan) (h retired scratch payload : Heap) : Prop where
  partition : ∃ rest, Split h retired (scratch ∪ rest) ∧ scratch.Disjoint rest
  payloadSub : HeapSub payload (p.slice (Arena.clearedRows h (retired.keys ∪ scratch.keys).toList))
  scratchSep : scratch.Disjoint payload
  cuts : ∃ cs, cs.map Cut.addr = p.old ∧ Inventory retired (cs.flatMap Cut.ids) ∧
    Cuts.linked retired cs .nil ∧ Cuts.Definitions retired cs
  renew : Renew.Ready ⟨p.d,scratch ∪ payload⟩ p.w payload
  source : Source p.vs p.w payload
  root : p.hook.root ∈ payload.keys
  pre : Live payload p.hook.pre
  post : Live payload p.hook.post
  last : Live payload p.stop
  pool : ∃ t, p.w.InPool t
  marks : MarksReady payload p.old p.vs p.w.result.2

def readRows (p : Plan) (retired scratch payload : Heap) : Finset ℕ :=
  retired.keys ∪ scratch.keys ∪ payload.keys ∪ p.stop.toList.toFinset

theorem Footprint.live {p : Plan} {h b a f : Heap} (foot : Footprint p h b a f) :
    readRows p b a f ⊆ h.keys := by
  obtain ⟨rest,part,_⟩ := foot.partition
  have payload : f.keys ⊆ h.keys := by
    intro i m
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (foot.payloadSub _ _ lk))
    rw [Plan.slice,updField_keys,Arena.clearedRows_keys] at live
    exact (Finset.mem_sdiff.mp live).1
  intro i m
  simp only [readRows, Finset.mem_union, List.mem_toFinset, Option.mem_toList] at m
  rcases m with ((mb|ma)|mf)|stop
  · rw [part.eq,Finmap.keys_union]
    exact Finset.mem_union_left _ mb
  · rw [part.eq,Finmap.keys_union,Finmap.keys_union]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ma)
  · exact payload mf
  · exact payload (foot.last _ stop)

private theorem sub_live {f g : Heap} {o : Option ℕ} (sub : HeapSub f g) (l : Live f o) : Live g o := by
  intro i e
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (l i e))
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sub _ r lk))

/-- Rebuild the slab partition after unrelated heap changes. The persistent
heap in the conclusion includes the newly supplied frame. -/
theorem Ready.frame_preserve {p : Plan} {h g b a f : Heap} (foot : Footprint p h b a f)
    (keep : Agrees h g (readRows p b a f)) : ∃ f', Ready p g f' := by
  obtain ⟨rest,ret,_scratch⟩ := foot.partition
  have left : HeapSub b g := fun i _ lk =>
    (keep i (by unfold readRows; simp [Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)])).trans (ret.read lk)
  let g₁ := Arena.clearedRows g b.keys.toList
  have first : Split g b g₁ := split_of_sub left
  have tmp : HeapSub a g₁ := by
    intro i r lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have off : i ∉ b := fun n => (rows_disjoint_union_right.mp ret.sep).1 i n m
    have rd : h.lookup i = some r := by
      rw [ret.eq, Finmap.lookup_union_right off, Finmap.lookup_union_left m]
      exact lk
    rw [Arena.clearedRows_lookup, ite_eq_right (by simpa [Finmap.mem_keys] using off)]
    exact (keep i (by unfold readRows; simp [Finmap.mem_keys.mpr m])).trans rd
  let g₂ := Arena.clearedRows g₁ a.keys.toList
  have second : Split g₁ a g₂ := split_of_sub tmp
  let f' := p.slice g₂
  have restEq : g₂ = Arena.clearedRows g (b.keys ∪ a.keys).toList := by
    apply Finmap.ext_lookup
    intro i
    change (Arena.clearedRows (Arena.clearedRows g b.keys.toList) a.keys.toList).lookup i = _
    simp only [Arena.clearedRows_lookup, Finset.mem_toList, Finset.mem_union]
    by_cases ha : i ∈ a.keys <;> by_cases hb : i ∈ b.keys <;> simp [ha,hb]
  have changeBase : Agrees (Arena.clearedRows h (b.keys ∪ a.keys).toList) g₂ f.keys := by
    rw [restEq]
    intro i hi
    simp only [Arena.clearedRows_lookup]
    rw [keep i (by unfold readRows; simp [hi])]
  have newPayload : HeapSub f f' := by
    intro i row lk
    exact ((changeBase.update p.stop 1 .nil) i
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))).trans (foot.payloadSub _ _ lk)
  have sep : a.Disjoint f' := TieBookWrapper.sepKeys (updField_keys ..) (rows_disjoint_comm second.sep) |>.symm
  have stop : ∀ i, p.stop = some i → i ∈ g₂ := by
    intro i eq
    have m := Finmap.mem_keys.mp (sub_live newPayload foot.last i eq)
    simpa only [f', Plan.slice, ← Finmap.mem_keys, updField_keys] using m
  have slice : p.slice g₁ = a ∪ f' := by
    unfold Plan.slice
    rw [second.eq, rows_union_comm second.sep, updField_union_left _ _ (rows_disjoint_comm second.sep) stop]
    exact rows_union_comm (rows_disjoint_comm sep)
  obtain ⟨cs,old,inv,links,defs⟩ := foot.cuts
  refine ⟨f',⟨b,g₁,cs,first,old,inv,links,defs,?_⟩,
    ⟨Cuts.path_mono foot.source.lane newPayload,foot.source.simple,foot.source.caches,foot.source.order⟩,
    ?_,sub_live newPayload foot.pre,sub_live newPayload foot.post,sub_live newPayload foot.last,foot.pool,?_⟩
  · exact slice.symm ▸ PhysMergerFinal.BackChain.RenewReady.reframe foot.renew foot.scratchSep sep newPayload
  · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp foot.root)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (newPayload _ r lk))
  · intro v mv r rd
    obtain ⟨q,lk⟩ := Finmap.mem_iff.mp (path_live foot.source.lane v mv)
    have same := Option.some.inj ((newPayload _ q lk).symm.trans rd)
    subst r
    rcases foot.marks v mv q lk with nil | ⟨i,ptr,old | ⟨⟨target,hit,tag⟩,away⟩⟩
    · exact .inl nil
    · exact .inr ⟨i,ptr,.inl old⟩
    exact .inr ⟨i,ptr,.inr ⟨⟨target,newPayload _ _ hit,tag⟩,away⟩⟩
#print axioms Ready.frame_preserve

end DCH.Unified.Merger.DisjointCoreBack.Slab

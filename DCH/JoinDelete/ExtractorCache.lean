module

public import DCH.JoinDelete.ExtractorFit
import Mathlib.Tactic

/-! Framing an installed extractor through its private merger records and
the shared coordinate fields. The new owner and leaf links use other fields
of the same stable base. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open SharedHandle.Alignment (Item addresses)
open scoped Classical

def cacheRows (dir l r : ℕ) (A B : List Cell) (es : List Item) :=
  [dir,l,r]++addresses A B++es.map Item.addr

private theorem thread_copy {h k root xs} (s : Thread h root xs)
    (keep : ∀ i∈root::xs.map Cell.addr,k.lookup i=h.lookup i)
    (base : ∀ c∈xs,Base k c) : Thread k root xs := by
  have same (i) (hi : i∈root::xs.map Cell.addr) (f) : FingerTree.Code.read k i f=FingerTree.Code.read h i f := by
    simp [FingerTree.Code.read,keep i hi]
  have front := s.forward.copy fun i hi => same i hi 1
  exact ⟨front,s.backward.copy (fun i hi => same i (by simpa using hi) 8),s.unique,build_chain xs front.2 (fun c hc =>
    ⟨(same _ (.tail _ (List.mem_map_of_mem hc)) _).trans (Chain.hasPayload s.cells hc).1,base c hc⟩)⟩

theorem ready_copy {m : Memory} {h : Storage} {I dir l r A B es}
    (ready : SharedHandle.Creation.Ready m I dir l r A B es)
    (keep : ∀ i∈cacheRows dir l r A B es,h.lookup i=m.heap.lookup i)
    (base : ∀ c∈A++B,Base h c) : SharedHandle.Creation.Ready ⟨m.regs,h⟩ I dir l r A B es := by
  have left (i) (hi : i∈l::A.map Cell.addr) := keep i (by
    simp [cacheRows,addresses] at hi ⊢
    exact hi.elim (fun eq => .inr (.inl eq)) (fun mem => .inr (.inr (.inr (.inl mem)))))
  have right (i) (hi : i∈r::B.map Cell.addr) := keep i (by
    simp [cacheRows,addresses] at hi ⊢
    exact hi.elim (fun eq => .inr (.inr (.inl eq))) (fun mem => .inr (.inr (.inr (.inr (.inl mem))))))
  have rd (i) (hi : i∈cacheRows dir l r A B es) (f) : FingerTree.Code.read h i f=FingerTree.Code.read m.heap i f := by
    simp [FingerTree.Code.read,keep _ hi]
  have roots := ready.roots
  refine ⟨ready.legal,⟨roots.current,?_,?_,thread_copy roots.leftSource left (fun c hc => base c (List.mem_append_left _ hc)),
    thread_copy roots.rightSource right (fun c hc => base c (List.mem_append_right _ hc))⟩,?_,ready.left,ready.right,ready.shells,
    ready.handles,ready.points,ready.side,?_,ready.reserved,ready.separate,ready.privateHeaders⟩
  · exact (rd _ (by simp [cacheRows]) _).trans roots.leftHeader
  · exact (rd _ (by simp [cacheRows]) _).trans roots.rightHeader
  · exact ⟨fun d => (rd _ (by simp [cacheRows]) _).trans (ready.directory.header d),
      fun d => (rd _ (by cases d <;> simp [cacheRows,SharedHandle.Creation.headers]) _).trans (ready.directory.parent d)⟩
  · intro e he
    obtain ⟨⟨b,valid⟩,backs,parent,mark⟩ := ready.refs e he
    have hand := rd e.addr (by simp [cacheRows,List.mem_map_of_mem (f:=Item.addr) he])
    have side (d c) (inc : e.group.owners.atSide d=some c) : c∈A++B := by
      have ok : c∈if d then B else A := ready.side d ▸ List.mem_filterMap.mpr ⟨e,he,inc⟩
      cases d <;> simp_all
    have shell (d c) (inc : e.group.owners.atSide d=some c) := rd c.addr
      (show c.addr∈cacheRows dir l r A B es by
        have found : c.addr∈addresses A B := List.mem_map_of_mem (side d c inc)
        exact List.mem_append_left _ (List.mem_append_right _ found))
    exact ⟨⟨b,⟨⟨(hand _).trans valid.primary,fun d => (hand _).trans (valid.shell d)⟩,valid.owned,
      fun d c inc => ⟨(valid.rows d c inc).1,(shell d c inc _).trans (valid.rows d c inc).2.1,base _ (side d c inc)⟩⟩⟩,
      fun d c inc => (shell d c inc _).trans (backs d c inc),(hand _).trans parent,(hand _).trans mark⟩

theorem touched {bound : List Binding} {low : Cell→Option ℕ} {outer out : List Cell}
    (par : bound.map Binding.parent=outer.map Cell.addr) (leaf : bound.map Binding.leaf=out.map Cell.addr)
    (base : bound.map Binding.base=out.map Cell.base) (old : bound.map Binding.old=outer.map low) {i}
    (hit : i∈bound.flatMap Binding.rows) :
    i∈outer.map Cell.addr ∨ i∈out.map Cell.addr ∨ i∈out.map Cell.base ∨ ∃ c∈outer,low c=some i := by
  obtain ⟨e,he,here⟩ := List.mem_flatMap.mp hit
  simp only [Binding.rows,List.cons_append,List.nil_append,List.mem_cons,Option.mem_toList] at here
  rcases here with rfl|rfl|rfl|inc
  · exact .inl (par ▸ List.mem_map_of_mem he)
  · exact .inr (.inl (leaf ▸ List.mem_map_of_mem he))
  · exact .inr (.inr (.inl (base ▸ List.mem_map_of_mem he)))
  · exact .inr (.inr (.inr ((Option.mem_def.mp inc) ▸ List.mem_map.mp (old ▸ List.mem_map_of_mem (f:=Binding.old) he))))

theorem ready_after_install {m : Memory} {h k z I dir l r A B es root owner outer} {out : List Cell} {bound low}
    (ready : SharedHandle.Creation.Ready m I dir l r A B es) (start : Extends h m.heap) (ext : Extends m.heap k)
    (outer_ : Chain h 1 outer)
    (bases : ∀ c∈out,c.base∈h.keys)
    (lower : ∀ c∈outer,Lower h c (low c))
    (rootLive : root∈h.keys) (ownerLive : owner∈h.keys)
    (shells : ∀ i∈addresses A B,i∉h.keys) (private_ : ∀ i∈[dir,l,r]++es.map Item.addr,i∉h.keys)
    (fresh : ∀ i∈out.map Cell.addr,i∉m.heap.keys)
    (parent : bound.map Binding.parent=outer.map Cell.addr) (leaf : bound.map Binding.leaf=out.map Cell.addr)
    (base : bound.map Binding.base=out.map Cell.base) (old : bound.map Binding.old=outer.map low)
    (frame : ∀ i∉root::owner::bound.flatMap Binding.rows,z.lookup i=k.lookup i)
    (coords : ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉retired bound → FingerTree.Code.read z i f=FingerTree.Code.read k i f)
    (noHeader : ∀ c∈A++B,c.base≠root ∧ c.base≠owner) :
    SharedHandle.Creation.Ready ⟨m.regs,z⟩ I dir l r A B es := by
  have operands (c) (hc : c∈A++B) : HasPayload m.heap c :=
    (List.mem_append.mp hc).elim (Chain.hasPayload ready.roots.leftSource.cells) (Chain.hasPayload ready.roots.rightSource.cells)
  have safe (i) (hi : i∈cacheRows dir l r A B es) : i∉h.keys := by
    simp only [cacheRows,List.mem_append] at hi
    rcases hi with (hdr|src)|mem
    · exact private_ _ (List.mem_append_left _ hdr)
    · exact shells _ src
    · exact private_ _ (List.mem_append_right _ mem)
  have live (i) (hi : i∈cacheRows dir l r A B es) : i∈m.heap.keys := by
    simp only [cacheRows,List.mem_append] at hi
    rcases hi with (hdr|src)|mem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
      rcases hdr with rfl|rfl|rfl
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.leftHeader).choose_spec.1
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.leftSource.forward.1).choose_spec.1
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.rightSource.forward.1).choose_spec.1
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp src
      exact Finmap.mem_of_lookup_eq_some (fetch (operands _ hc).1).choose_spec.1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      exact Finmap.mem_of_lookup_eq_some (fetch (ready.refs e he).2.2.1).choose_spec.1
  apply ready_copy ready
  · intro i hi
    have outside : i∉bound.flatMap Binding.rows := by
      intro hit
      rcases touched parent leaf base old hit with x|x|x|⟨c,hc,eq⟩
      · exact safe _ hi (outer_.live _ x)
      · exact fresh _ x (live i hi)
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp x
        exact safe _ hi (bases c hc)
      · exact safe _ hi (Finmap.mem_of_lookup_eq_some (fetch ((lower c hc).leaf _ eq).1.1).choose_spec.1)
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (live _ hi)))
    exact (frame _ (by simp [outside,show i≠root from fun eq => safe _ hi (eq ▸ rootLive),
      show i≠owner from fun eq => safe _ hi (eq ▸ ownerLive)])).trans ((ext _ _ lk).trans lk.symm)
  · intro c hc
    have payload := (operands c hc).2
    have alive : c.base∉retired bound := by
      intro hit
      obtain ⟨e,he,at_⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
      have found : e.old∈outer.map low := old ▸ List.mem_map_of_mem (f:=Binding.old) he
      obtain ⟨q,hq,match_⟩ := List.mem_map.mp found
      have link := ((lower q hq).leaf c.base (by simpa [match_,Option.mem_def] using at_)).1
      exact base_not_shell payload ⟨SourceSplice.Extends.read start link.1,by obtain ⟨r,lk,x,y⟩ := link.2;exact ⟨r,start _ _ lk,x,y⟩⟩ rfl
    obtain ⟨r,lk,x,y⟩ := payload
    have same (f) (hf : f=0 ∨ f=1) := coords c.base f hf (noHeader _ hc).1 (noHeader _ hc).2 alive
    have X := (same 0 (.inl rfl)).trans (show FingerTree.Code.read k c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,ext _ _ lk,x])
    obtain ⟨cell,lc,xx⟩ := fetch X
    exact ⟨cell,lc,xx,by simpa [FingerTree.Code.read,lc,ext _ _ lk,y] using same 1 (.inr rfl)⟩

end DCH.JoinDelete.Physical.ExtractorInstall

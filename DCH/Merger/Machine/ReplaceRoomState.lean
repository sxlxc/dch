module

public import DCH.Merger.Machine.ReplaceRoomScan

/-! The room allocations preserve the source table, public links and
caller packet. Each stored handle receives a disjoint pair of rows with
null incoming, outgoing and lost-equality fields. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice BridgeCode Capture SharedHandle SharedHandle.Creation SharedHandle.Alignment
open Publish (Allocated)
open scoped Classical

private theorem insert_comm (h : Storage) {i j : ℕ} (a b : Fin 9→Word) (ne : i≠j) :
    (h.insert i a).insert j b=(h.insert j b).insert i a := by
  apply Finmap.ext_lookup
  intro k
  by_cases eq : k=i
  · subst k;simp [Finmap.lookup_insert_of_ne _ ne]
  by_cases ex : k=j
  · subst k;simp [Finmap.lookup_insert_of_ne _ ne.symm]
  simp [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_insert_of_ne _ ex]

private theorem mirror_insert {base h ids} (old : Allocated base h ids) (i : ℕ) (row : Fin 9→Word) (fresh : i∉h.keys) :
    Allocated (base.insert i row) (h.insert i row) ids := by
  induction old with
  | nil => exact .nil
  | @push k js before j w away ih =>
    have no : i≠j := fun eq => fresh (eq ▸ (by simp [insertKeys]))
    have off : i∉k.keys := fun here => fresh (by simp [insertKeys,here])
    rw [insert_comm k w row no.symm]
    exact .push (ih off) _ _ (by simp [insertKeys,no.symm,away])

theorem Pair.mirror {base h ids p} (al : Allocated base h ids) (fresh : Pair.Fresh p h) (live : p.handle∈base.keys) :
    p.Fresh base ∧ Allocated (p.install base) (p.install h) ids := by
  have change_ := mirror_edit al (⟨some p.handle,7,.ptr p.outgoing⟩ : Edit) (fun a ha => Option.mem_some_iff.mp ha ▸ live)
  change Allocated (setField base p.handle 7 (.ptr p.outgoing)) (setField h p.handle 7 (.ptr p.outgoing)) ids at change_
  have out := mirror_insert change_ p.outgoing (initialRoom p.incoming) (by simpa only [set_keys] using fresh.out_)
  exact ⟨⟨live,fun m => fresh.out_ (base_live al m),fun m => fresh.inc (base_live al m),fresh.apart⟩,
    mirror_insert out _ _ (by simpa only [insertKeys,set_keys,Finset.mem_insert,not_or] using And.intro fresh.apart.symm fresh.inc)⟩

theorem Installed.mirror {base h k ids rs} (installed : Installed h k rs) (al : Allocated base h ids)
    (live : ∀ p∈rs,p.handle∈base.keys) :
    ∃ b,Installed base b rs ∧ Allocated b k ids ∧ ∀ i∈ids,k.lookup i=h.lookup i := by
  induction installed generalizing base with
  | done => exact ⟨_,.done _,al,fun _ _ => rfl⟩
  | @step h k rs p fresh _ ih =>
    have here := live p List.mem_cons_self
    obtain ⟨small,next⟩ := Pair.mirror al fresh here
    obtain ⟨b,dst,final,packet⟩ := ih next (fun q m => p.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (live q (.tail _ m))))
    refine ⟨b,.step p small dst,final,?_⟩
    intro i mem
    have old := al.listed i mem
    have ne : i≠p.handle := fun eq => separate_nodes al i mem (eq ▸ here)
    have o : i≠p.outgoing := fun eq => fresh.out_ (eq ▸ old)
    have a : i≠p.incoming := fun eq => fresh.inc (eq ▸ old)
    rw [packet i mem,Pair.install,Finmap.lookup_insert_of_ne _ a,Finmap.lookup_insert_of_ne _ o]
    exact Edit.outside (⟨some p.handle,7,.ptr p.outgoing⟩ : Edit) h i (by simpa using ne.symm)

theorem Installed.copy_read {h k rows} (inst : Installed h k rows) {i f w} (safe : f≠7) (rd : read h i f=some w) :
    read k i f=some w := (inst.read_old (Retained.read_live rd) f (.inr safe)).trans rd

theorem Installed.ready {m I dir l r A B es} (s : Ready m I dir l r A B es) {k rs} (inst : Installed m.heap k rs) :
    Ready ⟨m.regs,k⟩ I dir l r A B es := by
  have copyB {q : Cell} (own : Base m.heap q) : Base k q := by
    obtain ⟨w,lk,_,_⟩ := own
    exact base_copy (by exact ⟨w,lk,by assumption,by assumption⟩) (fun f hf => inst.read_old (Finmap.mem_of_lookup_eq_some lk)
      _ (.inr (by rcases hf with rfl|rfl <;> decide)))
  have thread (d : Bool) : Thread k (headers l r d) (cells d A B) := by
    have root : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact s.roots.leftSource | exact s.roots.rightSource
    have fw := Retained.links_transfer root.forward (fun _ _ _ => inst.copy_read (by decide))
    refine ⟨fw,Retained.links_transfer root.backward (fun _ _ _ => inst.copy_read (by decide)),root.unique,build_chain _ fw.2 ?_⟩
    intro q hq
    have pay := Chain.hasPayload root.cells hq
    exact ⟨inst.copy_read (by decide) pay.1,copyB pay.2⟩
  have directory : Directory k dir (headers l r) := ⟨fun d => inst.copy_read (by cases d <;> decide) (s.directory.header d),
    fun d => inst.copy_read (by decide) (s.directory.parent d)⟩
  refine ⟨s.legal,⟨s.roots.current,directory.header false,directory.header true,thread false,thread true⟩,directory,
    s.left,s.right,s.shells,s.handles,s.points,s.side,?_,s.reserved,s.separate,s.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,v⟩,bk,parent,mark⟩ := s.refs e he
  refine ⟨⟨b,⟨⟨inst.copy_read (by decide) v.primary,fun d => inst.copy_read (by cases d <;> decide) (v.shell d)⟩,v.owned,?_⟩⟩,
    fun d c h => inst.copy_read (by decide) (bk d c h),inst.copy_read (by decide) parent,inst.copy_read (by decide) mark⟩
  intro d c oc
  obtain ⟨p,addr,base⟩ := v.rows d c oc
  exact ⟨p,inst.copy_read (by decide) addr,copyB base⟩

structure Pair.Empty (h : Storage) (p : Pair) : Prop where
  slots : Slots h p.handle p.room (fun _ => none)
  blank : ∀ f,f≠3 → read h p.outgoing f=some .nil
  incoming : ∀ f : Fin 9,f=5 ∨ f=6 → read h p.incoming f=some .nil

theorem Pair.empty {h : Storage} {p : Pair} (fresh : p.Fresh h) : p.Empty (p.install h) := by
  have ho : p.handle≠p.outgoing := fun eq => fresh.out_ (eq ▸ fresh.live)
  have hi : p.handle≠p.incoming := fun eq => fresh.inc (eq ▸ fresh.live)
  have ptr : read (p.install h) p.handle 7=some (.ptr p.outgoing) := by
    unfold Pair.install
    simp only [FingerTree.Code.read,Finmap.lookup_insert_of_ne _ hi,Finmap.lookup_insert_of_ne _ ho]
    exact (set_read fresh.live ..).trans (by simp)
  have a (f) : read (p.install h) p.outgoing f=some (initialRoom p.incoming f) := by
    simp [Pair.install,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ fresh.apart]
  have b (f) : read (p.install h) p.incoming f=some .nil := by simp [Pair.install,FingerTree.Code.read]
  have empty (f : Fin 9) (ne : f≠3) : read (p.install h) p.outgoing f=some .nil := by simpa [initialRoom,ne] using a f
  refine ⟨⟨ptr,by simpa [Pair.room,initialRoom] using a 3,?_,?_⟩,empty,fun f _ => b f⟩
  · intro d _;cases d;exact b 0;exact empty 0 (by decide)
  · intro _ _ eq;contradiction

theorem Installed.empty {h k rs} (r : Installed h k rs) (nd : (rs.map Pair.handle).Nodup)
    (old : ∀ p∈rs,p.handle∈h.keys) {p} (m : p∈rs) : p.Empty k ∧ p.outgoing∉h.keys ∧ p.incoming∉h.keys := by
  induction r with
  | done => contradiction
  | @step h k rs q fresh tail ih =>
    obtain ⟨unique,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|mem
    · have was := Pair.empty fresh
      have live (i) (hi : i∈[p.handle,p.outgoing,p.incoming]) : i∈(p.install h).keys := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rw [p.keys]
        rcases hi with rfl|rfl|rfl <;> simp [fresh.live]
      have room : p.outgoing∉rs.map Pair.handle := by
        rintro mem;obtain ⟨v,hv,id⟩ := List.mem_map.mp mem;exact fresh.out_ (id ▸ old v (.tail _ hv))
      refine ⟨⟨⟨(tail.read_old (live _ (by simp)) _ (.inl unique)).trans was.slots.first,
        tail.copy_read (by decide) was.slots.second,fun d none_ => tail.copy_read (by decide) (was.slots.empty d none_),
        fun _ _ eq => by contradiction⟩,fun f ne => (tail.read_old (live _ (by simp)) f (.inl room)).trans (was.blank f ne),
        fun f hf => tail.copy_read (by rcases hf with rfl|rfl <;> decide) (was.incoming f hf)⟩,fresh.out_,fresh.inc⟩
    · obtain ⟨empty,out_,inc⟩ := ih rest (fun a hq => q.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (old a (.tail _ hq)))) mem
      exact ⟨empty,fun yes => out_ (q.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem yes)),
        fun yes => inc (q.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem yes))⟩

end DCH.Merger.Physical.PaperReplace.Rooms

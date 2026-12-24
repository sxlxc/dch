module

public import DCH.Merger.Machine.ReplaceContinuation
public import DCH.Merger.Machine.ReplaceRoomLayout

/-! The active source footprint survives the five physical releases.
Both old and newly allocated certificate rooms lie outside this footprint. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture
open scoped Classical

/-- Every physical record read by the source table, expressed using the
stable locator map. This description also applies before public stitching. -/
def activeRows (dir l r : ℕ) (A B : List Cell) (loc : Point→ℕ) :=
  [dir,l,r]++((A++B).map Cell.addr++(A++B).map Cell.base++((A++B).map Cell.point).map loc)

theorem active_cases {dir l r A B loc i} : i∈activeRows dir l r A B loc ↔
    i∈[dir,l,r] ∨ i∈(A++B).map Cell.addr ∨ i∈(A++B).map Cell.base ∨ i∈((A++B).map Cell.point).map loc := by
  simp only [activeRows,List.mem_append,or_assoc]

theorem staged_rows_live {m I dir l r A B loc seen} (s : Staged m I dir l r A B loc seen) :
    ∀i∈activeRows dir l r A B loc,i∈m.heap.keys := by
  have payload {c : Cell} (mem : c∈A++B) : HasPayload m.heap c :=
    (List.mem_append.mp mem).elim (fun z => Chain.hasPayload s.roots.leftSource.cells z) (fun z => Chain.hasPayload s.roots.rightSource.cells z)
  intro i hi
  rcases active_cases.mp hi with root|shell|base|pub
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at root
    rcases root with rfl|rfl|rfl
    · exact Retained.read_live (s.directory.header false)
    · exact Retained.read_live (s.directory.parent false)
    · exact Retained.read_live (s.directory.parent true)
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp shell;exact Retained.read_live (payload mem).1
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp base
    obtain ⟨_,lk,_,_⟩ := (payload mem).2;exact Finmap.mem_of_lookup_eq_some lk
  · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp pub;exact Retained.read_live (s.refs q mem).2.2.1

theorem SourceFrame.of_rows {h k dir l r A B loc}
    (rows : ∀i∈activeRows dir l r A B loc,∀f : Fin 9,f≠7 → read k i f=read h i f) :
    SourceFrame h k dir l r A B loc := by
  constructor
  · intro i m f hf w rd;exact (rows i (active_cases.mpr (.inl m)) f (by rintro rfl;simp at hf)).trans rd
  · intro c m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inl (List.mem_map_of_mem m)))) f (by rintro rfl;simp at hf)).trans rd
  · intro c m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inr (.inl (List.mem_map_of_mem m))))) f (by rintro rfl;simp at hf)).trans rd
  · intro q m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem m))))) f (by rintro rfl;simp at hf)).trans rd

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

abbrev SplicePost.chain (post : SplicePost was t I d p L dir l r A B es xs slots) :=
  patched (fun g => cells g A B) d post.guards.before xs post.guards.after_

theorem SplicePost.old_or_packet (post : SplicePost was t I d p L dir l r A B es xs slots) {c g} (hc : c∈post.chain g) :
    c∈A++B ∨ c∈xs := by
  by_cases hit : g=d
  · subst g;simp only [SplicePost.chain,patched,ite_true,List.mem_append] at hc
    rcases hc with (h|h)|h
    · apply Or.inl;apply Retained.side_in (d:=d);rw [post.guards.source];exact List.mem_append_left _ h
    · exact .inr h
    · apply Or.inl;apply Retained.side_in (d:=d);rw [post.guards.source];exact List.mem_append_right _ (.tail _ h)
  · exact .inl (Retained.side_in (show c∈cells g A B by simpa [SplicePost.chain,patched,hit] using hc))

theorem SplicePost.rooms_private (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (prev : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    ∀q∈(A++B).map Cell.point,∀f,room q f∉activeRows dir l r (post.chain false) (post.chain true) post.loc := by
  intro q hq f hit
  have private_ := prev q hq f
  have each {c : Cell} (h : c∈post.chain false++post.chain true) : ∃g,c∈post.chain g :=
    (List.mem_append.mp h).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  have ward := post.room_away atlas room arcs prev
  rcases active_cases.mp hit with hd|sh|bs|pub
  · apply private_;simp only [footprint,List.mem_cons,List.mem_append] at *;tauto
  · obtain ⟨c,h,eq⟩ := List.mem_map.mp sh;obtain ⟨g,hg⟩ := each h
    exact (ward g c hg q hq f).1 eq
  · obtain ⟨c,h,eq⟩ := List.mem_map.mp bs;obtain ⟨g,hg⟩ := each h
    exact (ward g c hg q hq f).2 eq
  · obtain ⟨y,hy,eq⟩ := List.mem_map.mp pub;obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hy
    obtain ⟨g,hg⟩ := each mem
    rcases post.old_or_packet hg with orig|fresh
    · have pt := List.mem_map_of_mem (f:=Cell.point) orig
      obtain ⟨en,m,_,addr⟩ := old.item pt
      have same := ((post.allHandles _ pt).1.symm.trans eq)
      exact private_ (by rw [←same,←addr];simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inr (List.mem_map_of_mem m)))))
    · obtain ⟨v,hv,pt⟩ := List.mem_map.mp hq
      obtain ⟨g,hg⟩ : ∃g,v∈cells g A B := (List.mem_append.mp hv).elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩)
      have fields := (arcs.slots g v hg).room rfl rfl
      exact (post.freshHandles c fresh).1 (eq ▸ pt ▸ fields.resident f)

theorem SplicePost.released_rows (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (prev : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,
      i∉[post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true] := by
  obtain ⟨m,erased,next⟩ := post.reclaimed
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pivot : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have rpriv := post.rooms_private old atlas arcs prev p pivot
  intro i hi
  have alive := staged_rows_live next i hi
  rw [erased] at alive
  simp only [Finmap.keys_erase,Finset.mem_erase] at alive
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨alive.2.2.1,alive.2.1,alive.1,fun eq => rpriv false (eq ▸ hi),fun eq => rpriv true (eq ▸ hi)⟩

end DCH.Merger.Physical.PaperReplace

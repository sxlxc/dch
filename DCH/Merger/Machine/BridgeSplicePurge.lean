module

public import DCH.Merger.Machine.BridgeRemoveTransaction
public import DCH.Merger.Machine.BridgeOldContacts
public import DCH.Merger.Machine.PaperSpliceStage

/-! Clear the cut bridge incidences on the actual heap returned by the
source splice. Both old public endpoints remain readable. The saved
directories are ready for FindBridge at the same return boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture
open scoped Classical

private theorem oldLive {h k : Storage} {i : ℕ} (mem : i∈h.keys)
    (same : ∀f w,read h i f=some w → read k i f=some w) : i∈k.keys := by
  obtain ⟨row,hr⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  exact Retained.read_live (same 0 (row 0) (by simp [FingerTree.Code.read,hr]))

private theorem filtered_mem {bank : Bool→List BridgeCode.Saved} {g f a} (h : a∈savedArcs (bank g) f) : a.row∈bankIds bank := by
  have group : a.row∈groupIds (bank g) f := List.mem_map_of_mem (f:=Arc.row) h
  cases g <;> cases f <;> simp only [bankIds,sideIds,List.mem_append] <;> tauto

theorem SplicePost.purge_bridges {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots)
    (atlas : Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (newPrivate : ∀g,∀ c∈patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g,
      ∀q∈(A++B).map Cell.point,∀f,c.addr≠room q f ∧ c.base≠room q f) :
    let edits := touched p room (atlas.data p)
    ∃u,(purge.code 5).Runs t u purge.cost t.size ∧ u.heap=unmark t.heap edits ∧
      (∀j f,read u.heap j f=if j∈edits ∧ f=0 then some .nil else read t.heap j f) ∧
      (∀g,SavedRows u g (patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) (post.bank g)) ∧
      ∀k,k∉[32,33,34] → u.reg k=t.reg k := by
  let src := patched (fun g => cells g A B) d post.guards.before xs post.guards.after_
  let edits := touched p room (atlas.data p)
  obtain ⟨m,heap,state⟩ := post.staged
  have gm : post.guards.old∈cells d A B := (congrArg (fun ys => post.guards.old∈ys) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have before (f) : PurgeInput was (locate es) room p f (atlas.data p f) :=
    post.guards.point ▸ atlas.purge_input arcs gm f
  have opposite {c : Cell} (hc : c∈cells (!d) A B) : c∈src false++src true := by
    have member : c∈src (!d) := by cases d <;> simpa [src,patched] using hc
    cases d <;> first | exact List.mem_append_right _ member | exact List.mem_append_left _ member
  have side (f) (x : Data) (mx : x∈atlas.data p f) : x.contact∈cells (!d) A B :=
    (atlas.members d post.guards.old gm f x (by rwa [post.guards.point])).2.2
  have pivotM : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have contactM (f) (x : Data) (mx : x∈atlas.data p f) : x.contact.point∈(A++B).map Cell.point :=
    List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (side f x mx))
  have kept (q) (m : q∈(A++B).map Cell.point) (f) := post.privateRows (room q f) (private_ q m f)
  have input (f) : PurgeInput t.heap post.loc room p f (atlas.data p f) := by
    let v := before f
    refine ⟨fun x mx => kept p pivotM f _ _ (v.row x mx),?_,?_,oldLive v.resident (kept _ pivotM _)⟩
    · intro x mx
      exact heap ▸ (state.stable.rows _ (List.mem_map_of_mem (opposite (side f x mx)))).1
    · intro x mx
      have c := v.remote x mx
      let valid := atlas.genuine d post.guards.old gm f x (by rwa [post.guards.point])
      have far : x.contact.point≠p := by
        cases f
        · have lt := valid.adjacent.2.2.1
          exact fun eq => lt.ne (congrArg Prod.fst (eq.trans post.guards.point.symm))
        · have lt := valid.adjacent.2.2.1
          exact fun eq => lt.ne (congrArg Prod.fst (post.guards.point.trans eq.symm))
      have same := post.retainedHandles _ (List.mem_map_of_mem (Retained.side_in (side f x mx))) far
      exact ⟨(same.2 7).trans c.first,kept _ (contactM f x mx) _ 3 _ c.second,fun g => oldLive (c.resident g) (kept _ (contactM f x mx) _)⟩
  have live := fun j (hj : j∈edits) => touched_old input hj
  have earlier := fun j (hj : j∈edits) => touched_old before hj
  have nil_ : t.reg 5=.nil := post.ports.2.2.2.2.2.2.2.2.2.1
  have original : Slots was (locate es p) (room p) (atlas.data p) := post.guards.point ▸ arcs.slots d post.guards.old gm
  have ports := post.captured (room p) (atlas.data p) original
  obtain ⟨u,clear_,heap',regs⟩ := purge_run t p (atlas.data p) post.loc room input ports nil_
  refine ⟨u,clear_,heap',fun j f => heap' ▸ unmark_read live j f,?_,regs⟩
  intro g;let b := post.rows g
  refine ⟨b.fits,b.live,b.sep,fun f => heap' ▸ directories_kept live (b.rows f) ?_,fun f => (regs _ (by cases g <;> cases f <;> decide)).trans (b.heads f)⟩
  intro a ma
  have away : a.row∉edits := fun hit => post.bypasses.2.2 _ (filtered_mem ma) (earlier _ hit)
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp ma
  have curr := (b.live s (List.mem_filter.mp mem).1).2
  have far (i) (ne : ∀q∈(A++B).map Cell.point,∀f,i≠room q f) : i∉edits := by
    have one (f) : i∉Capture.addresses f p room (atlas.data p f) := by
      cases h : atlas.data p f with
      | none => simp [Capture.addresses]
      | some x => simp [Capture.addresses,ne p pivotM f,ne x.contact.point (contactM f x h) (!f)]
    exact fun bad => (List.mem_append.mp bad).elim (one false) (one true)
  exact ⟨away,far _ (fun q h f => (newPrivate _ _ curr q h f).1),far _ (fun q h f => (newPrivate _ _ curr q h f).2)⟩

end DCH.Merger.Physical.PaperReplace

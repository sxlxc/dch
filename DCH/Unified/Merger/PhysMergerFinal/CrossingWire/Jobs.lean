module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Result

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open scoped Classical

/-- Contact search and the live lane index supply these semantic job fields. -/
structure JobSpec (x : Data) (p : Item) where
  left : Loc
  right : Loc
  west : Arc
  east : Arc
  pair : contacts p.event = some (left.node,right.node)
  ports : (p.job left right west east .nil).Ports x
  members : (p.job left right west east .nil).ends ⊆ x.all

def JobSpec.job {x : Data} {p : Item} (a : JobSpec x p) (next_ : Word) :=
  p.job a.left a.right a.west a.east next_

def JobSpec.nextSites (ps : List Item) (p : Item) :=
  front (sideIds ps p.site.polarity)

inductive ItemJobs (x : Data) : List Item → List Job → Prop
  | nil : ItemJobs x [] []
  | cons {p ps js} (a : JobSpec x p) (tail : ItemJobs x ps js) :
      ItemJobs x (p::ps) (a.job (JobSpec.nextSites ps p)::js)

theorem ItemJobs.boxes {x : Data} {ps : List Item} {js : List Job}
    (a : ItemJobs x ps js) : js.map Job.box = boxIds ps := by
  induction a with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons _) ih

theorem ItemJobs.sites {x : Data} {ps : List Item} {js : List Job}
    (a : ItemJobs x ps js) : DisjointCoreBack.sites js = ps.map (fun p => p.site.addr) := by
  induction a with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons _) ih

theorem ItemJobs.members {x : Data} {ps : List Item} {js : List Job}
    (a : ItemJobs x ps js) : ∀ j ∈ js, j.ends ⊆ x.all := by
  induction a with
  | nil => simp
  | cons a _ ih =>
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact a.members
    exact ih _ m

theorem ItemJobs.exists_of_specs {x : Data} {ps : List Item}
    (specs : ∀ p ∈ ps, Nonempty (JobSpec x p)) : ∃ jobs, ItemJobs x ps jobs := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    obtain ⟨a⟩ := specs p List.mem_cons_self
    obtain ⟨_,tail⟩ := ih (fun _ m => specs _ (.tail _ m))
    exact ⟨_,.cons a tail⟩

theorem Tape.hit {h : Heap} {f : Fin 10} {pre ps : List (ℕ × Row)} {r : ℕ × Row}
    (a : Tape h f (pre++r::ps)) :
    h.lookup r.1 = some (Function.update r.2 f (front (ps.map Prod.fst))) := by
  induction pre with
  | nil => exact a.1
  | cons u pre ih => exact ih a.2

theorem header_at {c : Heap} {pre ps : List Item} {p : Item}
    (a : Tape c 1 (sideTape (pre++p::ps) p.site.polarity)) :
    c.lookup p.site.addr = some (siteRow p.site p.before (JobSpec.nextSites ps p)) := by
  have tape : Tape c 1 (sideTape pre p.site.polarity ++ p.header :: sideTape ps p.site.polarity) := by
    simpa [sideTape] using a
  refine tape.hit.trans (congrArg some ?_)
  funext i; fin_cases i <;> rfl

/-- Publishes the physical fields of the jobs, in the same order as the events. -/
theorem inventory_assignments {s : WireStore} {d c f : Heap} {ps : List Item} {x : Data} {js}
    (a : Inventory s d c f ps) (jobs : ItemJobs x ps js)
    (edges : ∀ p ∈ ps, p.edges.Ready f p.event)
    (awayBox : ∀ i ∈ d, Away x i) (awaySite : ∀ i ∈ c, Away x i) :
    Assignments x s.heap js (ps.map Item.event) := by
  suffices ∀ (pre tail : List Item) (zs : List Job), ps = pre++tail → ItemJobs x tail zs →
      Assignments x s.heap zs (tail.map Item.event) by
    exact this [] ps js rfl jobs
  intro pre tail zs eq match_
  induction match_ generalizing pre with
  | nil => trivial
  | @cons p tail zs spec rest ih =>
    have mem : p ∈ ps := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
    have b : Tape d 6 (boxTape pre ++ p.box :: boxTape tail) := by
      simpa [eq,boxTape] using a.boxRows
    have lk := b.hit
    have hdr := header_at (eq ▸ a.siteRows p.site.polarity)
    have q := edges _ mem
    refine ⟨⟨rfl,spec.pair,q.src,q.dst,?_,a.split.read hdr,rfl,
      awaySite _ (Finmap.mem_of_lookup_eq_some hdr),awayBox _ (Finmap.mem_of_lookup_eq_some lk),
      spec.ports⟩,ih (pre++[p]) (by simpa [List.append_assoc] using eq)⟩
    refine ⟨_,lookup_frame a.split (TieBookWrapper.leftRead lk),?_,?_⟩
    · rfl
    rw [boxHead,rest.boxes]
    rfl

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire

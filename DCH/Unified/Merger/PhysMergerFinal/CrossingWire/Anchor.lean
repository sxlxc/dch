module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Segments

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Archive (top)
open DisjointCoreCreate.Incident (Read Ready Route start)
open scoped Classical

/-- A crossing is anchored after the owner has been installed. Its empty
payload makes the route terminate at the high vertex immediately. -/
theorem crossing_anchor {h : Heap} {z : SiteData} {o : OwnerRec} {b a : Word}
    (own : z.owner = some o) (nil : z.inner = [])
    (hdr : h.lookup z.addr = some (siteRow z b a))
    (lo : h.lookup z.lo.addr = some (boundRow z.lo))
    (hi : h.lookup z.hi.addr = some (boundRow z.hi))
    (left : Anchor.Linked h z.lo.vertex) (right : Anchor.Linked h z.hi.vertex) :
    Ready h z a ∧ ∀ v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast, Anchor.Linked h v := by
  obtain ⟨r,rd,_⟩ := right.1
  obtain ⟨_,lk,_⟩ := left.1
  refine ⟨⟨⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,
    ⟨_,lo,rfl⟩,⟨_,hi,rfl⟩,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),
    r 1,⟨_,rd,rfl⟩,?_⟩,?_⟩
  · simp [start,own,nil]
    exact .done
  intro v m
  simp [nil] at m
  rcases m with rfl|rfl
  · exact left
  exact right

theorem crossing_reindex {h : Heap} {z : SiteData} {b a : Word}
    (hdr : h.lookup z.addr = some (siteRow z b a))
    (lo : h.lookup z.lo.addr = some (boundRow z.lo))
    (hi : h.lookup z.hi.addr = some (boundRow z.hi))
    (kl : z.lo.kind = .equality) (kh : z.hi.kind = .equality) :
    ∀ high, Reindex.Writes h z high [] := by
  intro high
  have lk : h.lookup (z.endAt high).addr = some (boundRow (z.endAt high)) := by
    cases high <;> assumption
  have kind : (z.endAt high).kind = .equality := by cases high <;> assumption
  have p : Read h z.addr (if high then 3 else 2) (.ptr (z.endAt high).addr) :=
    ⟨_,hdr,by cases high <;> rfl⟩
  have q : Read h (z.endAt high).addr 0 (.scalar (z.endAt high).kind.code) := ⟨_,lk,rfl⟩
  exact ⟨[],[],rfl,⟨p,q,by simp [kind]⟩,p,q,by simp [kind]⟩

/-- Handoff to a segment requires the original splice boundary rows and the
owner-installed crossing headers to be live in the incoming Stage 3 heap. -/
theorem segment_ready {h : Heap} {seg : Segment} (updates : seg.updates = [])
    (ends : seg.ends.Ready h)
    (rows : ∀ (pre : List SiteData) (z : SiteData) (tail : List SiteData), seg.fresh = pre++z::tail →
      ∃ prev o, z.owner = some o ∧ z.inner = [] ∧
        h.lookup z.addr = some (siteRow z prev (top tail)) ∧
        h.lookup z.lo.addr = some (boundRow z.lo) ∧ h.lookup z.hi.addr = some (boundRow z.hi) ∧
        z.lo.kind = .equality ∧ z.hi.kind = .equality ∧
        Anchor.Linked h z.lo.vertex ∧ Anchor.Linked h z.hi.vertex) :
    seg.Ready h := by
  have paths (pre ss : List SiteData) (eq : seg.fresh = pre++ss) :
      Reindex.Path h ss [] ∧ Anchor.Path h ss := by
    induction ss generalizing pre with
    | nil => exact ⟨.nil _,trivial⟩
    | cons z ss ih =>
      obtain ⟨prev,o,own,nil,hdr,lo,hi,kl,kh,l,r⟩ := rows pre z ss eq
      have w := crossing_reindex hdr lo hi kl kh
      obtain ⟨rr,aa⟩ := ih (pre++[z]) (by simpa [List.append_assoc] using eq)
      exact ⟨Reindex.Path.cons (w false) (w true) ⟨_,hdr,rfl⟩ rr,
        crossing_anchor own nil hdr lo hi l r,aa⟩
  obtain ⟨r,a⟩ := paths [] seg.fresh rfl
  exact ⟨updates.symm ▸ r,by rw [updates]; exact a,ends⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire

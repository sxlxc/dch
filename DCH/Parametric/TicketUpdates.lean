module

public import DCH.Parametric.TicketCarries
public import DCH.Parametric.ErasureHistory

/-! An outer operation reads only the ticket dictionary of its old live
set, extended by the one incoming line on insertion. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean Finset
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point next : ℕ→Point} {tag tag' : Point→ℕ} {j : ℕ}

theorem add_relabel (s : Dynamic hs A hp point tag j) (p : Point) (big : 256≤j)
    (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p∉s.outer.epoch.lines) (ticket : point (tag p)=p)
    (agree : AgreesOn point next tag tag' (↑(Insert.insert p s.outer.epoch.lines) : Set Point)) :
    let z := s.outer.add p big room fresh
    applyAdded hp point tag (degree j) s.index z.data=applyAdded hp next tag' (degree j) s.index z.data := by
  let f := s.outer
  let vs := f.store.views f.valid
  let z := s.outer.add p big room fresh
  let g := degree j
  let S := Insert.insert p s.outer.epoch.lines
  let pool := S.image tag
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  obtain ⟨seed,line,issued,steps⟩ := add_stages f p big room fresh
  have cov : covered vs=s.outer.epoch.lines := frame_covered _
  have sep : separate (seed::vs) := by
    apply List.pairwise_cons.mpr;refine ⟨?_,frame_separate f⟩
    intro v m;rw [line,disjoint_singleton_left]
    exact fun inc => fresh (cov ▸ mem_covered.mpr ⟨_,m,inc⟩)
  have cv : covered (seed::vs) = S := by rw [covered_cons,line,cov,singleton_union]
  have valid (q) (m : q∈S) : point (tag q)=q := (mem_insert.mp m).elim (fun e => e ▸ ticket) (s.tickets _)
  have tickets : Admits point tag pool (seed::vs) := by
    intro v m q inc;have inc' : q∈S := cv ▸ mem_covered.mpr ⟨_,m,inc⟩
    exact ⟨valid _ inc',mem_image_of_mem _ inc'⟩
  have dec (i) (hi : i∈pool) : point i=next i := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi;exact (agree q hq).2
  have tags (q) (hq : q∈covered (seed::vs)) : tag q=tag' q := (agree q (show q∈S from cv ▸ hq)).1
  have inj := ticket_inj valid
  have stage := s.staged.enlarge (image_mono tag (subset_insert p s.outer.epoch.lines))
  have post := stage_exchange arity hp point tag s.index pool inj vs [] [seed] stage (frame_separate f) sep
    (tickets.part (fun _ m => List.mem_cons_of_mem _ m)) tickets
  rw [show payloads [seed]=seed.payloads from List.append_nil _] at post
  have tx : transact hp point tag g s.index [] seed.payloads=transact hp next tag' g s.index [] seed.payloads := by
    obtain ⟨a,ok,_⟩ := stage.valid
    apply transact_congr arity hp s.index ok pool stage.scope inj dec
    · simp
    · intro r hr a ha;exact tags _ (mem_covered.mpr ⟨_,List.mem_cons_self,view_owns_arc seed hr ha⟩)
    · exact view_allow seed tag pool (fun q m => (tickets seed List.mem_cons_self q m).2)
    · exact fun r m => ⟨_,view_good seed r m⟩
  have rest := steps.relabel arity hp _ pool inj dec tags sep tickets post
  change publishAll hp point tag g (transact hp point tag g s.index [] seed.payloads).ret z.data.joins=
    publishAll hp next tag' g (transact hp point tag g s.index [] seed.payloads).ret z.data.joins at rest
  have born : (describe none none (z.data.singleton.born.map Piece.points)).ret=seed.payloads := by rw [issued];rfl
  change applyAdded hp point tag g s.index z.data=applyAdded hp next tag' g s.index z.data
  simp only [applyAdded,born,←tx,rest]

theorem erase_relabel (s : Dynamic hs A hp point tag j) (i : Address) (c : Cell (epochHeight j))
    (lookup : s.outer.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D)
    (agree : AgreesOn point next tag tag' (↑s.outer.epoch.lines : Set Point)) :
    let z := s.outer.erase i c lookup alive big mon
    applyRemoved hp point tag (degree j) s.index z.data=applyRemoved hp next tag' (degree j) s.index z.data := by
  let f := s.outer
  let z := f.erase i c lookup alive big mon
  let old := f.store.view f.valid c.slot
  let fresh := z.after.store.view z.after.valid c.slot
  let g := degree j
  let pool := f.epoch.lines.image tag
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  obtain ⟨rest,pre,post,live,same,window⟩ := erase_stages f i c lookup alive big mon
  have cv (q) (m : q∈old.lines) : q∈f.epoch.lines := by
    rw [←frame_covered f];exact mem_covered.mpr ⟨old,pre.mem_iff.mpr List.mem_cons_self,m⟩
  have cv' (q) (m : q∈fresh.lines) : q∈f.epoch.lines := cv q (mem_erase.mp (same ▸ m)).2
  have named := agree c.line (cv c.line live)
  have ne : tag z.data.primary.point=tag' z.data.primary.point := z.line ▸ named.1
  have decoder : point (tag z.data.primary.point)=next (tag z.data.primary.point) := z.line ▸ named.2
  have dec (k) (m : k∈pool) : point k=next k := by obtain ⟨q,hq,rfl⟩ := mem_image.mp m;exact (agree q hq).2
  change applyRemoved hp point tag g s.index z.data=applyRemoved hp next tag' g s.index z.data
  cases ep : z.data.patch with
  | none => simp only [applyRemoved,ep,←ne,discard_congr hp s.index _ decoder]
  | some pat =>
    rw [ep] at window
    obtain ⟨l,r,before,after_⟩ : ∃ l r,old.payloads=l++patchOld pat++r ∧ fresh.payloads=l++patchNew pat++r := by
      cases window with | visible p l r a b => exact ⟨l,r,a,b⟩
    have oldMember x (m : x∈patchOld pat) : x∈old.payloads := before ▸ List.mem_append_left _ (List.mem_append_right _ m)
    have newMember x (m : x∈patchNew pat) : x∈fresh.payloads := after_ ▸ List.mem_append_left _ (List.mem_append_right _ m)
    have ids (f : Point→ℕ) := (handles_reports f pat.left pat.right pat.retired).symm
    let retired := pat.retired.flatMap (fun c => c.points.map tag)
    have idEq : retired=pat.retired.flatMap (fun c => c.points.map tag') := by
      change pat.retired.flatMap _=_;rw [ids,ids];apply handles_congr
      intro r m a ha;exact (agree _ (cv _ (view_owns_arc old (oldMember _ m) ha))).1
    obtain ⟨a,valid,_⟩ := s.staged.valid
    have tx : transact hp point tag g s.index retired (patchNew pat)=transact hp next tag' g s.index retired (patchNew pat) := by
      apply transact_congr arity hp s.index valid pool s.staged.scope (ticket_inj s.tickets) dec
      · intro k hit;change k∈pat.retired.flatMap _ at hit;rw [ids] at hit
        obtain ⟨_,x,m,a,ma,rfl,_⟩ := mem_reportHandles.mp hit
        exact mem_image_of_mem _ (cv _ (view_owns_arc old (oldMember x m) ma))
      · intro x m a ma;exact (agree _ (cv' _ (view_owns_arc fresh (newMember _ m) ma))).1
      · intro x m a ma;exact mem_image_of_mem _ (cv' _ (view_owns_arc fresh (newMember _ m) ma))
      · intro x m;exact ⟨_,view_good fresh x (newMember x m)⟩
    have drop := discard_congr hp (transact hp point tag g s.index retired (patchNew pat)).ret _ decoder
    dsimp only [retired] at tx drop idEq
    simp only [applyRemoved,ep,applyPatch,←idEq,←ne,←tx,drop]

end DCH.Parametric.Outer.Catalog.Dynamic

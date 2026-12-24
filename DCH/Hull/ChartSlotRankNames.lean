module

public import DCH.Hull.ChartSlotRankRows
import Mathlib.Tactic

/-! Transport the rank headers, route directory and release spine through a heap injection. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {v b : Tagged hs hp j} {e : Slot.Table (epochHeight j)}
  {r : Route (epochHeight j)} {z k : Rows 6} {K J : Rows 9}
  {g : Names} {free count : Word} {bs : Buckets (Route h)} {addr : Route h → ℕ}

def mapTable (g : Names) (tab : Slot.Table h) : Slot.Table h := ⟨g ∘ tab.addr,tab.next⟩
def mapPayload (g : Names) (p : Slot.Payload) :=
  Payload.mk (word g p.block) (word g p.chunks) (word g p.owners)

theorem map_first (g : Names) (a : Route h → ℕ) (rs : List (Route h)) :
    word g (Slot.first a rs)=Slot.first (g ∘ a) rs := by cases rs <;> rfl

theorem map_front (g : Names) (ids : List ℕ) :
    word g (front ids .nil)=front (ids.map g) .nil := by cases ids <;> rfl

theorem map_chain (emb : Embeds g ∅ m k) (ok : Slot.Chain addr m rs) :
    Slot.Chain (g ∘ addr) k rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨row,rd,next⟩,tail⟩ := ok
    exact ⟨⟨_,emb.localRow _ _ rd,(congrArg (word g) next).trans (map_first g _ _)⟩,ih tail⟩

theorem map_headers (emb : Embeds g ∅ m k) (ok : Blocks.Table addr m ids bs) :
    Blocks.Table (g ∘ addr) k (ids.map g) bs := by
  induction ok with
  | empty => exact .empty
  | cons top _ ih =>
    obtain ⟨row,rd,f,l,n,p⟩ := top
    exact .cons ⟨_,emb.localRow _ _ rd,(congrArg (word g) f).trans (map_first g _ _),
      (congrArg (word g) l).trans (map_first g _ _),congrArg (word g) n,
      (congrArg (word g) p).trans (map_front g _)⟩ ih

theorem map_pool (emb : Embeds g ∅ m k) (ok : Pool tab m free count rs) :
    Pool (mapTable g tab) k (word g free) (word g count) rs := by
  refine ⟨⟨ok.table.bound,?_⟩,?_,?_⟩
  · intro u known
    obtain ⟨row,rd,eq⟩ := ok.table.read _ known
    exact ⟨_,emb.localRow _ _ rd,congrArg (word g) eq⟩
  · rcases ok.count_ with ⟨zero,null⟩|eq
    · exact Or.inl ⟨zero,congrArg (word g) null⟩
    · exact Or.inr (congrArg (word g) eq)
  · obtain ⟨xs,eq,all_,chain,ptr⟩ := ok.available
    exact ⟨xs,eq,all_,map_chain emb chain,(congrArg (word g) ptr).trans (map_first g _ _)⟩

theorem map_spine (emb : Embeds g ∅ m k) (ok : Arena.SpineAt (F:=4) 5 m ids) :
    Arena.SpineAt (F:=4) 5 k (ids.map g) := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨⟨row,rd,ptr⟩,tail⟩ := ok
    exact ⟨⟨_,emb.localRow _ _ rd,(congrArg (word g) ptr).trans (map_front g _)⟩,ih tail⟩

theorem map_release (emb : Embeds g ∅ m k) (ok : Release m free) : Release k (word g free) := by
  obtain ⟨xs,spine,nd,keys,ptr⟩ := ok
  refine ⟨xs.map g,map_spine emb spine,nd.map g.injective,?_,
    (congrArg (word g) ptr).trans (map_front g _)⟩
  ext;simp [emb.keys,←keys]

theorem map_separate (g : Names) (ok : Separated tab ids) :
    Separated (mapTable g tab) (ids.map g) := by
  intro i mem u known hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact ok _ ha _ known (g.injective hit)

theorem map_state (emb : Embeds g ∅ m k) {x : Fin 24 → Word}
    (ok : Blocks.State v db ids ⟨x ∘ Fin.castAdd 8,m⟩ m) :
    Blocks.State v (mapTable g db) (ids.map g) ⟨HeapFrame.row g x ∘ Fin.castAdd 8,k⟩ k := by
  have sep := map_separate g ok.ready.separated
  have rank := ok.ready.rank
  refine ⟨⟨(congrArg (word g) ok.ready.root).trans (map_front g _),?_,
    map_pool emb ok.ready.pool,⟨map_headers emb rank.header,fun _ mem => map_chain emb (rank.rows _ mem),
    rank.unique.map g.injective,sep.disjoint rank.names,rank.names,rank.distinct⟩,
    sep,map_release emb ok.ready.release⟩,?_⟩
  · rcases ok.ready.level with ⟨large,null⟩|eq
    · exact Or.inl ⟨large,congrArg (word g) null⟩
    · exact Or.inr (congrArg (word g) eq)
  · rw [emb.card];simpa using ok.space

theorem map_content (emb : Embeds g ∅ m k) (ok : tab.Valid m) {u : Route h} (hit : tab.Known u) :
    content k (mapTable g tab) u=mapPayload g (content m tab u) := by
  obtain ⟨row,rd,_⟩ := ok.read u hit
  unfold Group.content
  change Payload.atRow ((k.lookup (g (tab.addr u))).getD _)=_
  rw [rd,emb.localRow _ _ rd];rfl

theorem content_live (old : Over m H) (closed : Closed H)
    (ok : tab.Valid m) {u : Route h} (hit : tab.Known u)
    (held : ∀i∈H.keys,g i=i) : mapPayload g (content m tab u)=content m tab u := by
  obtain ⟨row,rd,_⟩ := ok.read u hit
  obtain ⟨v,found,rfl⟩ := old.lookup rd
  unfold Group.content;rw [rd]
  change Payload.mk (word g (v 2)) (word g (v 3)) (word g (v 4))=_
  rw [live_fixed (closed _ _ found 2) held,live_fixed (closed _ _ found 3) held,
    live_fixed (closed _ _ found 4) held];rfl

theorem Committed.map {x y : Fin 24 → Word}
    (ok : Committed v b db e js m z r x y)
    (emb : Embeds g ∅ z k) (state : Blocks.State v db ids ⟨x ∘ Fin.castAdd 8,m⟩ m)
    (old : Over m H) (live : Opened H x) (held : ∀i∈H.keys,g i=i) :
    Committed v b db (mapTable g e) (js.map g) m k r x (HeapFrame.row g y) := by
  refine ⟨map_state emb ok.state,⟨ok.extends_.lower,ok.extends_.upper,?_⟩,ok.known,
    congrArg (word g) ok.pointer,ok.carried,ok.ranks,?_,?_,?_⟩
  · intro u used
    change g (e.addr u)=_
    rw [ok.extends_.held u used]
    obtain ⟨_,rd,_⟩ := state.ready.pool.table.read _ used
    obtain ⟨_,found,_⟩ := old.lookup rd
    exact held _ (Finmap.mem_of_lookup_eq_some found)
  · rw [map_content emb ok.state.ready.pool.table ok.known,ok.roots]
    unfold offer mapPayload
    rw [live_fixed (live.2 16) held,live_fixed (live.2 17) held,live_fixed (live.2 18) held]
  · intro u known ne
    rw [map_content emb ok.state.ready.pool.table (ok.extends_.known known),ok.kept _ known ne]
    exact content_live old live.1 state.ready.pool.table known held
  · intro i
    rw [row_apply,ok.saved];exact live_fixed (live.2 _) held

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

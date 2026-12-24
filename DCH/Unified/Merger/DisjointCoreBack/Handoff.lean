module
public import DCH.Unified.Merger.DisjointCoreBack.PlacedRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront PerturbCmp Filter MergerCharges
open TieBookWrapper (values delivered Returned)
open DCH.JoinDelete.Physical (Directory)

structure Repair (d : Directory) (I J : Inputs) (K G : Finset Point) (q : Point)
    (u u' : Point → ℕ) (p : Plan) (y : Data) (h : Heap) : Prop where
  layout : Skeleton y p.hull (values d J G u') (delivered I J q) h
  names : RimRows I J q u u' y
  arcs : ∀ᶠ t in levels, Arcs y I J K G q t
  index : Catalog p y J G u'
  base : ∀ w ∈ y.all, ∀ i ∈ w.base, w.point.pt ∈ J.points ∧ i = d.base w.point.pt
  relabel : ∀ b, nodes y b = nodes p.x b ∧ tags y b = tags p.x b ∧ path y b = path p.x b
  contour : Hull.Contour p.x y p.hull.pre p.jobs p.hull.post
    (p.hull.edges (values d J G u') (delivered I J q))
  interval : (p.hull.pre :: (Hull.ids (values d J G u') (delivered I J q) ++
    [p.hull.post])).Sublist (y.hull.map Loc.addr)

variable {d : Directory} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Point → ℕ} {p : Plan}
  {y : Data} {h H f : Heap}

theorem Repair.tagged (a : Repair d I J K G q u u' p y h)
    (track : Tracks p.x (installed p.jumps p.jobs) h) :
    Layout y p.hull (values d J G u') (delivered I J q) h := by
  refine ⟨a.layout,?_,?_⟩
  · intro b
    obtain ⟨m,n,k⟩ := a.relabel b
    rw [Index,addr,m,n,k,a.index.jump]
    exact track.lane b
  intro b c ne
  rw [(a.relabel b).1,(a.relabel c).1]
  exact track.apart b c ne

theorem Repair.payload (a : Repair d I J K G q u u' p y h)
    (e : PerturbedEdit I K side q L J G flip) :
    Hull.Payload (values d J G u') h (delivered I J q) := by
  obtain ⟨legal,eq⟩ := ordinaryEdit e
  intro w m
  obtain ⟨v,n,pt,id⟩ := a.index.names _ (TieBookWrapper.delivered_mem legal eq _ m)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨b,virtual,_,_,_,_,row⟩ := a.layout.cells _ i hi
  have real_ : (y.lane (Tie.leader J G w))[i].base ≠ none := by
    rw [Ne,virtual,Loc.virtual,pt,real];split_ifs <;> simp
  obtain ⟨k,base⟩ := Option.ne_none_iff_exists'.mp real_
  have link := (a.base _ (inAll n) k base).2
  rw [pt] at link
  have first := row.saved 0 (by intro k; contradiction) (by intro k; contradiction)
  have bit := row.saved 4 (by intro k; contradiction) (by intro k; contradiction)
  change Hull.Field h _ 0 (optPtr _) at first
  change Hull.Field h _ 4 (TieBookWrapper.bit _) at bit
  rw [base,link,id] at first
  rw [b,id] at bit
  exact ⟨first,bit⟩

theorem Repair.ready (a : Repair d I J K G q u u' p y h)
    (e : PerturbedEdit I K side q L J G flip) :
    Hull.Route p.x h p.hull.pre p.jobs p.hull.post (p.hull.edges (values d J G u') (delivered I J q)) ∧
    Hull.Ready p.hull (values d J G u') (delivered I J q) h ∧
    (flip = true → (delivered I J q).length = 1) := by
  have sub := DisjointCoreCreate.addresses a.layout.hull
  have key (i) (m : i ∈ y.hull.map Loc.addr) : i ∈ h.keys ∧ i ≠ p.hull.root := by
    have k := List.mem_toFinset.mpr (sub m)
    rw [← a.layout.inv.keys,Finmap.keys_erase,Finset.mem_erase] at k
    exact k.symm
  have header := a.layout.header 0 (by decide)
  obtain ⟨_,rd,_⟩ := header
  have path := a.contour.route a.layout (fun d => (a.relabel d).1) (by
    rw [Hull.Window.edges,(Hull.ends ..).1,List.cons_append]
    exact a.layout.simple.sublist a.interval)
  refine ⟨path,⟨⟨a.layout.simple.sublist a.interval,
    fun i m => (key i (a.interval.subset m)).1⟩,
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd),?_,a.payload e⟩,?_⟩
  · exact fun m => (key _ (a.interval.subset (.tail _ m))).2 rfl
  intro yes
  cases e with
  | replace => contradiction
  | flip _ _ m => simp [delivered,Tie.visible_point m]

theorem Hull.split_strip {zs : List Job} {g : Heap} (a : Hull.Boxes f g zs) (s : Split H h g) :
    Split (strip H zs) h f := by
  induction zs generalizing H g with
  | nil => have eq : g = f := a;exact eq ▸ s
  | cons z zs ih =>
    obtain ⟨⟨_,lk,_⟩,tail⟩ := a
    exact ih tail (Hull.releaseBox (s:=⟨fun _ => .nil,H⟩) (z:=z) s
      (Finmap.mem_of_lookup_eq_some lk))

theorem sameCore {g : Heap} (a : Split H h f) (b : Split H g f) : h = g := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · rw [Finmap.lookup_eq_none.mpr (fun n => a.sep _ n m),Finmap.lookup_eq_none.mpr (fun n => b.sep _ n m)]
  have read (k : Heap) (s : Split H k f) : H.lookup i = k.lookup i := by
    rw [s.eq,rows_union_comm s.sep,Finmap.lookup_union_right m]
  exact (read _ a).symm.trans (read _ b)

end DCH.Unified.Merger.DisjointCoreBack

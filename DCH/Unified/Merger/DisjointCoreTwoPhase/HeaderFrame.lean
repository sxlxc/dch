module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.GeometricInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

variable {s : State} {z y : SiteData} {p q l r w a b : Word} {xs : List SiteData}
    {d : WindowData} {x : Data} {root : ℕ} {f g : Heap}

def put (s : State) (z : SiteData) (p q a b w : Word) : State :=
  ⟨s.reg,s.heap.insert z.addr (siteRow z p q a b w)⟩

private theorem cache_ne (v : Loc) : cached v ≠ siteRow z p q l r w := by
  intro eq
  have e : Word.scalar v.point.tag.code = .ptr z.lo.addr := congrFun eq 2
  contradiction

private theorem line_ne (e : Line) : lineRow e ≠ siteRow z p q l r w := by
  intro eq
  have h : Word.nil = z.flags := congrFun eq 6
  unfold SiteData.flags at h
  contradiction

private theorem rewrite_row (i j : Word) :
    Function.update (Function.update (siteRow z p q l r w) 7 i) 8 j = siteRow z p q i j w := by
  funext k
  fin_cases k <;> rfl

theorem early (j : Fin 10) (le : j.val ≤ 3) :
    siteRow z p q a b w j = siteRow z p q l r w j := by
  rw [← rewrite_row (l:=l) (r:=r) a b,Function.update_of_ne (show j ≠ 8 by omega),
    Function.update_of_ne (show j ≠ 7 by omega)]

theorem reads {lane} (data : Reads f lane y)
    (move : ∀ i row, f.lookup i = some row → ∃ v, g.lookup i = some v ∧
      (v = row ∨ row = siteRow z p q l r w ∧ v = siteRow z p q a b w)) :
    Reads g lane y := by
  have cache {v} (h : Shadow.Cache f v) : Shadow.Cache g v := by
    obtain ⟨u,lk,hu|⟨bad,_⟩⟩ := move _ _ h
    · rwa [hu] at lk
    exact (cache_ne _ bad).elim
  have cell {i row} (h : f.lookup i = some row) :
      ∃ v, g.lookup i = some v ∧ ∀ j : Fin 10, j.val ≤ 3 → v j = row j := by
    obtain ⟨v,lk,rfl|⟨rfl,rfl⟩⟩ := move _ _ h
    · exact ⟨_,lk,fun _ _ => rfl⟩
    exact ⟨_,lk,early⟩
  have face {high v n} (h : Shadow.Facing f high v n) : Shadow.Facing g high v n := by
    obtain ⟨c,⟨_,lk,ptr⟩,adj⟩ := h
    obtain ⟨_,rd,same⟩ := cell lk
    refine ⟨cache c,⟨_,rd,(same _ (by cases high <;> decide)).trans ptr⟩,?_⟩
    intro u m
    obtain ⟨cc,_,read,key⟩ := adj u m
    obtain ⟨_,found,eq⟩ := cell read
    exact ⟨cache cc,_,found,(eq _ (by decide)).trans key⟩
  have tagged {n} (h : Shadow.Cached f n) : Shadow.Cached g n := by
    intro v m
    obtain ⟨_,lk,one,two,three⟩ := h v m
    obtain ⟨_,rd,same⟩ := cell lk
    exact ⟨_,rd,(same _ (by decide)).trans one,(same _ (by decide)).trans two,
      (same _ (by decide)).trans three⟩
  refine ⟨fun h => ⟨face (data.faces h).1,face (data.faces h).2⟩,?_⟩
  intro e m
  obtain ⟨lk,h,k,i,j⟩ := data.lines e m
  obtain ⟨_,rd,rfl|⟨bad,_⟩⟩ := move _ _ lk
  · exact ⟨rd,cache h,cache k,tagged i,tagged j⟩
  exact (line_ne _ bad).elim

theorem opened {lane} (data : OpenedSite s lane y)
    (hd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (off : z.addr ∉ y.storage) : OpenedSite (put s z p q a b w) lane y := by
  obtain ⟨f,part,rd,i,j,m,n,u,row,tree⟩ := data.tree
  let v := siteRow z p q a b w
  refine ⟨data.plain,data.separate,?_,data.inner,data.length,f.insert z.addr v,
    swapSplit ((swapSplit part).insert off v),?_,?_⟩
  · intro e mem
    have lk := data.lines e mem
    have ne : e.addr ≠ z.addr := by
      intro eq
      rw [eq,hd] at lk
      exact line_ne _ (Option.some.inj lk).symm
    exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  · apply reads (z:=z) (p:=p) (q:=q) (l:=l) (r:=r) (w:=w) (a:=a) (b:=b) rd
    intro k t lk
    have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1
    rw [Finmap.lookup_erase_ne ne] at lk ⊢
    by_cases eq : k = z.addr
    · subst k
      exact ⟨_,Finmap.lookup_insert _,.inr ⟨Option.some.inj (((swapSplit part).read lk).symm.trans hd),rfl⟩⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans lk,.inl rfl⟩
  by_cases eq : y.addr = z.addr
  · have h := (swapSplit part).read row
    rw [eq,hd] at h
    have e := Option.some.inj h

    refine ⟨i,j,a,b,u,?_,tree⟩
    rw [eq,Finmap.lookup_insert]
    unfold v
    rw [← rewrite_row (l:=l) (r:=r) a b,e,rewrite_row]
  exact ⟨i,j,m,n,u,(Finmap.lookup_insert_of_ne _ eq).trans row,tree⟩

theorem worklist (data : Worklist f xs) (keep : Phase.ReadsOn f g (xs.flatMap SiteData.ids)) :
    Worklist g xs := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨⟨_,_,_,_,_,_,hd,lo,hi⟩,tail⟩ := data
    rw [List.flatMap_cons,Phase.ids_eq] at keep
    exact ⟨⟨_,_,_,_,_,_,keep _ (by simp) _ hd,keep _ (by simp) _ lo,keep _ (by simp) _ hi⟩,
      ih tail (fun _ m => keep _ (List.mem_append_right _ m))⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame

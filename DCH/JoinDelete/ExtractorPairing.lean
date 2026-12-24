module

public import DCH.JoinDelete.ExtractorReturn
import Mathlib.Tactic

/-! Match the permanent hull with the returned merger output. Coordinate
ownership proves separation of the update footprints across different
points. Freshness and the old downward link resolve the same-point cases. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

structure Lower (h : Storage) (c : Cell) (old : Option ℕ) : Prop where
  downward : FingerTree.Code.read h c.addr 5=some (ptr old)
  leaf : ∀ i∈old,HasPayload h ⟨i,c.base,c.point⟩ ∧ FingerTree.Code.read h i 5=some .nil

def PointsAt (h : Storage) (i : ℕ) (p : Point) :=
  (∃ c : Cell,c.addr=i ∧ c.point=p ∧ HasPayload h c) ∨ (∃ c : Cell,c.base=i ∧ c.point=p ∧ Base h c)

theorem PointsAt.unique {h i p q} (a : PointsAt h i p) (b : PointsAt h i q) : p=q := by
  rcases a with ⟨c,hc,rfl,one⟩|⟨c,hc,rfl,one⟩ <;> rcases b with ⟨t,ht,rfl,two⟩|⟨t,ht,rfl,two⟩
  · exact shell_same one two (hc.trans ht.symm)
  · exact False.elim ((base_not_shell two one) (ht.trans hc.symm))
  · exact False.elim ((base_not_shell one two) (hc.trans ht.symm))
  · exact base_same one two (hc.trans ht.symm)

def entry (src out : Cell) (old : Option ℕ) (handle : ℕ) : Binding := ⟨src.addr,out.addr,src.base,handle,old⟩

private theorem pair_rows {oldHeap h : Storage} {a b : Cell} {old : Option ℕ} {loc : ℕ}
    (left : HasPayload oldHeap a) (right : HasPayload h b) (keep : Extends oldHeap h)
    (fresh : b.addr∉oldHeap.keys) (link : Lower oldHeap a old) (same : a.point=b.point) :
    let e := entry a b old loc
    e.rows.Nodup ∧ ∀ i∈e.rows,PointsAt h i a.point := by
  have lift {c : Cell} (p : HasPayload oldHeap c) : HasPayload h c :=
    ⟨SourceSplice.Extends.read keep p.1,by obtain ⟨r,lk,x,y⟩ := p.2;exact ⟨r,keep _ _ lk,x,y⟩⟩
  have aa := lift left
  have parentFresh : a.addr≠b.addr := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some (fetch left.1).choose_spec.1)
  have ao (i : ℕ) (hi : i∈old) : a.addr≠i := by
    intro eq
    have lower := link.downward
    have old_ : old=some i := hi
    rw [old_,eq] at lower
    have bad := lower.symm.trans (link.leaf i hi).2
    cases bad
  have bo (i : ℕ) (hi : i∈old) : b.addr≠i := by
    obtain ⟨r,lk,_⟩ := fetch (link.leaf i hi).1.1
    exact fun eq => fresh (eq.symm ▸ Finmap.mem_of_lookup_eq_some lk)
  constructor
  · cases pos : old with
    | none => simp [entry,Binding.rows,parentFresh,Ne.symm (base_not_shell aa.2 aa),Ne.symm (base_not_shell aa.2 right)]
    | some i =>
      have below := (link.leaf i pos).1
      have nz := base_not_shell left.2 below
      change a.base≠i at nz
      simp [entry,Binding.rows,parentFresh,Ne.symm (base_not_shell aa.2 aa),Ne.symm (base_not_shell aa.2 right),
        ao i pos,bo i pos,nz]
  · intro i hi
    simp only [entry,Binding.rows,List.cons_append,List.nil_append,List.mem_cons,Option.mem_toList] at hi
    rcases hi with rfl|rfl|rfl|pos
    · exact .inl ⟨a,rfl,rfl,aa⟩
    · exact .inl ⟨b,rfl,same.symm,right⟩
    · exact .inr ⟨a,rfl,rfl,aa.2⟩
    · exact .inl ⟨⟨i,a.base,a.point⟩,rfl,rfl,lift (link.leaf i pos).1⟩

private theorem pairLists {h k : Storage} (xs ys : List Cell) (old : Cell→Option ℕ) (loc : Point→ℕ)
    (ext : Extends h k) (x : Chain h 1 xs) (y : Chain k 1 ys) (pts : xs.map Cell.point=ys.map Cell.point)
    (bases : ∀ c∈xs,∀ q∈ys,c.point=q.point → c.base=q.base)
    (low : ∀ c∈xs,Lower h c (old c)) (new_ : ∀ c∈ys,c.addr∉h.keys) (handles : LocatorPublication.Published k loc ys) :
    ∃ zs : List (Binding×Point), let es := zs.map Prod.fst
      es.map Binding.parent=xs.map Cell.addr ∧ es.map Binding.leaf=ys.map Cell.addr ∧
      es.map Binding.base=ys.map Cell.base ∧ es.map Binding.old=xs.map old ∧ zs.map Prod.snd=xs.map Cell.point ∧ BeforeList k es ∧
      (∀ z∈zs,z.1.rows.Nodup ∧ ∀ i∈z.1.rows,PointsAt k i z.2) ∧
      ∀ i∈es.flatMap Binding.rows,i∈xs.map Cell.addr ∨ i∈ys.map Cell.addr ∨ i∈xs.map Cell.base ∨
        ∃ c∈xs,old c=some i := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys=[] := List.map_eq_nil_iff.mp pts.symm
    exact ⟨[],rfl,rfl,rfl,rfl,rfl,trivial,by simp,by simp⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at pts
    | cons b ys =>
      obtain ⟨pt,tail⟩ := List.cons.inj pts
      obtain ⟨as,ap,al,ab,ao,points,ready,rows,touched⟩ := ih ys x.tail y.tail tail
        (fun c hc q hq => bases _ (.tail _ hc) _ (.tail _ hq)) (fun c hc => low _ (.tail _ hc)) (fun q hq => new_ _ (.tail _ hq))
        (fun q hq => handles _ (.tail _ hq))
      let e := entry a b (old a) (loc b.point)
      have ah := Chain.hasPayload x List.mem_cons_self
      have bh := Chain.hasPayload y List.mem_cons_self
      have eq := bases _ List.mem_cons_self _ List.mem_cons_self pt
      have hd (f) (cells : List Cell) (mapped : (as.map Prod.fst).map f=cells.map Cell.addr) :
          headOf f (as.map Prod.fst)=head cells := by
        change ptr (((as.map Prod.fst).head?).map f)=_
        rw [←List.head?_map,mapped,List.head?_map];cases cells <;> rfl
      have pnext : FingerTree.Code.read h a.addr 1=some (head xs) := by obtain ⟨r,lk,_,v,_⟩ := x;simp [FingerTree.Code.read,lk,v]
      have lnext : FingerTree.Code.read k b.addr 1=some (head ys) := by obtain ⟨r,lk,_,v,_⟩ := y;simp [FingerTree.Code.read,lk,v]
      have at_ := low a List.mem_cons_self
      have first : Before k e (headOf Binding.parent (as.map Prod.fst)) (headOf Binding.leaf (as.map Prod.fst)) :=
        ⟨hd _ _ ap ▸ SourceSplice.Extends.read ext pnext,hd _ _ al ▸ lnext,by simpa only [e,entry,eq] using bh.1,handles _ List.mem_cons_self,
          SourceSplice.Extends.read ext at_.downward,by obtain ⟨_,lk,_,_⟩ := ah.2;exact Finmap.mem_of_lookup_eq_some (ext _ _ lk),
          fun i hi => by obtain ⟨_,lk,_⟩ := fetch (at_.leaf i hi).1.1;exact Finmap.mem_of_lookup_eq_some (ext _ _ lk)⟩
      refine ⟨(e,a.point)::as,congrArg (a.addr::·) ap,congrArg (b.addr::·) al,by change a.base::_=b.base::_;rw [eq,ab],congrArg (old a::·) ao,congrArg (a.point::·) points,⟨first,ready⟩,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hs
        · exact pair_rows ah bh ext (new_ _ List.mem_cons_self) at_ pt
        · exact rows _ hs
      · intro i hi
        rcases List.mem_append.mp hi with item|rest
        · simp only [e,entry,Binding.rows,List.cons_append,List.nil_append,List.mem_cons,Option.mem_toList] at item
          rcases item with rfl|rfl|rfl|o <;> simp_all
        · rcases touched _ rest with t|t|t|⟨q,hq,pos⟩
          · exact .inl (.tail _ t)
          · exact .inr (.inl (.tail _ t))
          · exact .inr (.inr (.inl (.tail _ t)))
          · exact .inr (.inr (.inr ⟨q,.tail _ hq,pos⟩))

/-- The coordinate payload of an older occurrence supplies its ownership
even after its merger handle is gone. Only the actual returned spine must
be fresh relative to the smaller child's final forest. -/
theorem prepare {h k d S} (outer out : List Cell) (low : Cell→Option ℕ) (loc : Point→ℕ)
    (ext : Extends h k) (src : JoinVisibility.HullList d h S outer) (reply : JoinVisibility.HullList d k S out)
    (lower : ∀ c∈outer,Lower h c (low c)) (fresh : ∀ c∈out,c.addr∉h.keys)
    (handles : LocatorPublication.Published k loc out) :
    ∃ es,es.map Binding.parent=outer.map Cell.addr ∧ es.map Binding.leaf=out.map Cell.addr ∧
      es.map Binding.base=out.map Cell.base ∧ es.map Binding.old=outer.map low ∧ (es.flatMap Binding.rows).Nodup ∧ BeforeList k es ∧
      ∀ i∈es.flatMap Binding.rows,i∈outer.map Cell.addr ∨ i∈out.map Cell.addr ∨ i∈outer.map Cell.base ∨ ∃ c∈outer,low c=some i := by
  obtain ⟨zs,ps,ls,bs,os,vals,rows,separate,foot⟩ := pairLists outer out low loc ext src.chain reply.chain
    (src.points.trans reply.points.symm) (fun c hc q hq eq => (src.handles _ hc).trans ((congrArg d.base eq).trans (reply.handles _ hq).symm))
    lower fresh handles
  have unique : (zs.map Prod.snd).Nodup := vals ▸ src.points ▸ (upperChain_increasing S).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  refine ⟨_,ps,ls,bs,os,?_,rows,foot⟩
  rw [List.flatMap_map,List.nodup_flatMap]
  refine ⟨fun z hz => (separate z hz).1,?_⟩
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp unique)
  intro a b ha hb different i l r
  exact different (((separate _ ha).2 _ l).unique ((separate _ hb).2 _ r))

end DCH.JoinDelete.Physical.ExtractorInstall

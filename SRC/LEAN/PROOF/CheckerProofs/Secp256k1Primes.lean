module

public import PROOF.CheckerProofs.Lucas

public section

namespace Checker.Primes

theorem prime_3 : Nat.Prime 3 :=
  prime_of_certificate 2 [2] (by decide +kernel)
    Nat.prime_two

theorem prime_7 : Nat.Prime 7 :=
  prime_of_certificate 3 [2, 3] (by decide +kernel)
    ⟨Nat.prime_two, prime_3⟩

theorem prime_5 : Nat.Prime 5 :=
  prime_of_certificate 2 [2, 2] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two⟩

theorem prime_13441 : Nat.Prime 13441 :=
  prime_of_certificate 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_7⟩

theorem prime_29 : Nat.Prime 29 :=
  prime_of_certificate 2 [2, 2, 7] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_7⟩

theorem prime_31 : Nat.Prime 31 :=
  prime_of_certificate 3 [2, 3, 5] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5⟩

theorem prime_11 : Nat.Prime 11 :=
  prime_of_certificate 2 [2, 5] (by decide +kernel)
    ⟨Nat.prime_two, prime_5⟩

theorem prime_13 : Nat.Prime 13 :=
  prime_of_certificate 2 [2, 2, 3] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3⟩

theorem prime_7723 : Nat.Prime 7723 :=
  prime_of_certificate 3 [2, 3, 3, 3, 11, 13] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_11, prime_13⟩

theorem prime_17 : Nat.Prime 17 :=
  prime_of_certificate 3 [2, 2, 2, 2] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two⟩

theorem prime_443 : Nat.Prime 443 :=
  prime_of_certificate 2 [2, 13, 17] (by decide +kernel)
    ⟨Nat.prime_two, prime_13, prime_17⟩

theorem prime_887 : Nat.Prime 887 :=
  prime_of_certificate 5 [2, 443] (by decide +kernel)
    ⟨Nat.prime_two, prime_443⟩

theorem prime_5323 : Nat.Prime 5323 :=
  prime_of_certificate 5 [2, 3, 887] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_887⟩

theorem prime_131 : Nat.Prime 131 :=
  prime_of_certificate 2 [2, 5, 13] (by decide +kernel)
    ⟨Nat.prime_two, prime_5, prime_13⟩

theorem prime_2621 : Nat.Prime 2621 :=
  prime_of_certificate 2 [2, 2, 5, 131] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_131⟩

theorem prime_24809 : Nat.Prime 24809 :=
  prime_of_certificate 6 [2, 2, 2, 7, 443] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_443⟩

theorem prime_97 : Nat.Prime 97 :=
  prime_of_certificate 5 [2, 2, 2, 2, 2, 3] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3⟩

theorem prime_971 : Nat.Prime 971 :=
  prime_of_certificate 6 [2, 5, 97] (by decide +kernel)
    ⟨Nat.prime_two, prime_5, prime_97⟩

theorem prime_1373 : Nat.Prime 1373 :=
  prime_of_certificate 2 [2, 2, 7, 7, 7] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_7, prime_7, prime_7⟩

theorem prime_13331831 : Nat.Prime 13331831 :=
  prime_of_certificate 13 [2, 5, 971, 1373] (by decide +kernel)
    ⟨Nat.prime_two, prime_5, prime_971, prime_1373⟩

theorem prime_173378833005251801 : Nat.Prime 173378833005251801 :=
  prime_of_certificate 6 [2, 2, 2, 5, 5, 2621, 24809, 13331831] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_2621, prime_24809, prime_13331831⟩

theorem prime_22149492674086928081353 : Nat.Prime 22149492674086928081353 :=
  prime_of_certificate 5 [2, 2, 2, 3, 5323, 173378833005251801] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_5323, prime_173378833005251801⟩

theorem prime_132896956044521568488119 : Nat.Prime 132896956044521568488119 :=
  prime_of_certificate 6 [2, 3, 22149492674086928081353] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_22149492674086928081353⟩

theorem prime_271 : Nat.Prime 271 :=
  prime_of_certificate 6 [2, 3, 3, 3, 5] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_5⟩

theorem prime_1627 : Nat.Prime 1627 :=
  prime_of_certificate 3 [2, 3, 271] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_271⟩

theorem prime_41 : Nat.Prime 41 :=
  prime_of_certificate 6 [2, 2, 2, 5] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5⟩

theorem prime_83 : Nat.Prime 83 :=
  prime_of_certificate 2 [2, 41] (by decide +kernel)
    ⟨Nat.prime_two, prime_41⟩

theorem prime_2657 : Nat.Prime 2657 :=
  prime_of_certificate 3 [2, 2, 2, 2, 2, 83] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_83⟩

theorem prime_67 : Nat.Prime 67 :=
  prime_of_certificate 2 [2, 3, 11] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_11⟩

theorem prime_4423 : Nat.Prime 4423 :=
  prime_of_certificate 3 [2, 3, 11, 67] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_11, prime_67⟩

theorem prime_103 : Nat.Prime 103 :=
  prime_of_certificate 5 [2, 3, 17] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_17⟩

theorem prime_41201 : Nat.Prime 41201 :=
  prime_of_certificate 3 [2, 2, 2, 2, 5, 5, 103] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_103⟩

theorem prime_101 : Nat.Prime 101 :=
  prime_of_certificate 2 [2, 2, 5, 5] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_5⟩

theorem prime_239 : Nat.Prime 239 :=
  prime_of_certificate 7 [2, 7, 17] (by decide +kernel)
    ⟨Nat.prime_two, prime_7, prime_17⟩

theorem prime_96557 : Nat.Prime 96557 :=
  prime_of_certificate 2 [2, 2, 101, 239] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_101, prime_239⟩

theorem prime_19 : Nat.Prime 19 :=
  prime_of_certificate 2 [2, 3, 3] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3⟩

theorem prime_419 : Nat.Prime 419 :=
  prime_of_certificate 2 [2, 11, 19] (by decide +kernel)
    ⟨Nat.prime_two, prime_11, prime_19⟩

theorem prime_20113 : Nat.Prime 20113 :=
  prime_of_certificate 10 [2, 2, 2, 2, 3, 419] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_419⟩

theorem prime_1206781 : Nat.Prime 1206781 :=
  prime_of_certificate 10 [2, 2, 3, 5, 20113] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_20113⟩

theorem prime_7240687 : Nat.Prime 7240687 :=
  prime_of_certificate 3 [2, 3, 1206781] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_1206781⟩

theorem prime_53 : Nat.Prime 53 :=
  prime_of_certificate 2 [2, 2, 13] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_13⟩

theorem prime_107590001 : Nat.Prime 107590001 :=
  prime_of_certificate 3 [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_5, prime_5, prime_5, prime_7, prime_29, prime_53⟩

theorem prime_255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 :=
  prime_of_certificate 3 [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_7, prime_11, prime_1627, prime_2657, prime_4423, prime_41201, prime_96557, prime_7240687, prime_107590001⟩

theorem prime_205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 :=
  prime_of_certificate 10 [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5, prime_29, prime_29, prime_31, prime_7723, prime_132896956044521568488119, prime_255515944373312847190720520512484175977⟩

/-- The field prime of secp256k1, `2^256 - 2^32 - 977`, is prime. -/
theorem prime_p : Nat.Prime 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F :=
  prime_of_certificate 3 [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_7, prime_13441, prime_205115282021455665897114700593932402728804164701536103180137503955397371⟩

theorem prime_37 : Nat.Prime 37 :=
  prime_of_certificate 2 [2, 2, 3, 3] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3⟩

theorem prime_149 : Nat.Prime 149 :=
  prime_of_certificate 2 [2, 2, 37] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_37⟩

theorem prime_631 : Nat.Prime 631 :=
  prime_of_certificate 3 [2, 3, 3, 5, 7] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3, prime_5, prime_7⟩

theorem prime_23 : Nat.Prime 23 :=
  prime_of_certificate 5 [2, 11] (by decide +kernel)
    ⟨Nat.prime_two, prime_11⟩

theorem prime_16699 : Nat.Prime 16699 :=
  prime_of_certificate 3 [2, 3, 11, 11, 23] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_11, prime_11, prime_23⟩

theorem prime_2861 : Nat.Prime 2861 :=
  prime_of_certificate 2 [2, 2, 5, 11, 13] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_11, prime_13⟩

theorem prime_85831 : Nat.Prime 85831 :=
  prime_of_certificate 3 [2, 3, 5, 2861] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5, prime_2861⟩

theorem prime_2011 : Nat.Prime 2011 :=
  prime_of_certificate 3 [2, 3, 5, 67] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5, prime_67⟩

theorem prime_4681609 : Nat.Prime 4681609 :=
  prime_of_certificate 23 [2, 2, 2, 3, 97, 2011] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_97, prime_2011⟩

theorem prime_107361793816595537 : Nat.Prime 107361793816595537 :=
  prime_of_certificate 3 [2, 2, 2, 2, 16699, 85831, 4681609] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_16699, prime_85831, prime_4681609⟩

theorem prime_59 : Nat.Prime 59 :=
  prime_of_certificate 2 [2, 29] (by decide +kernel)
    ⟨Nat.prime_two, prime_29⟩

theorem prime_4051 : Nat.Prime 4051 :=
  prime_of_certificate 10 [2, 3, 3, 3, 3, 5, 5] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3, prime_3, prime_3, prime_5, prime_5⟩

theorem prime_113 : Nat.Prime 113 :=
  prime_of_certificate 3 [2, 2, 2, 2, 7] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7⟩

theorem prime_120233 : Nat.Prime 120233 :=
  prime_of_certificate 3 [2, 2, 2, 7, 19, 113] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_19, prime_113⟩

theorem prime_199 : Nat.Prime 199 :=
  prime_of_certificate 3 [2, 3, 3, 11] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_3, prime_11⟩

theorem prime_797 : Nat.Prime 797 :=
  prime_of_certificate 2 [2, 2, 199] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_199⟩

theorem prime_9349 : Nat.Prime 9349 :=
  prime_of_certificate 2 [2, 2, 3, 19, 41] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_19, prime_41⟩

theorem prime_44706919 : Nat.Prime 44706919 :=
  prime_of_certificate 6 [2, 3, 797, 9349] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_797, prime_9349⟩

theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 :=
  prime_of_certificate 3 [2, 2, 2, 17, 59, 4051, 120233, 44706919] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_17, prime_59, prime_4051, prime_120233, prime_44706919⟩

theorem prime_109 : Nat.Prime 109 :=
  prime_of_certificate 6 [2, 2, 3, 3, 3] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3⟩

theorem prime_73 : Nat.Prime 73 :=
  prime_of_certificate 5 [2, 2, 2, 3, 3] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_3⟩

theorem prime_293 : Nat.Prime 293 :=
  prime_of_certificate 2 [2, 2, 73] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_73⟩

theorem prime_2731 : Nat.Prime 2731 :=
  prime_of_certificate 3 [2, 3, 5, 7, 13] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_13⟩

theorem prime_305873 : Nat.Prime 305873 :=
  prime_of_certificate 3 [2, 2, 2, 2, 7, 2731] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_7, prime_2731⟩

theorem prime_1409 : Nat.Prime 1409 :=
  prime_of_certificate 3 [2, 2, 2, 2, 2, 2, 2, 11] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_11⟩

theorem prime_28181 : Nat.Prime 28181 :=
  prime_of_certificate 2 [2, 2, 5, 1409] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_1409⟩

theorem prime_545358713 : Nat.Prime 545358713 :=
  prime_of_certificate 5 [2, 2, 2, 41, 59, 28181] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_41, prime_59, prime_28181⟩

theorem prime_461 : Nat.Prime 461 :=
  prime_of_certificate 2 [2, 2, 5, 23] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_5, prime_23⟩

theorem prime_1871 : Nat.Prime 1871 :=
  prime_of_certificate 14 [2, 5, 11, 17] (by decide +kernel)
    ⟨Nat.prime_two, prime_5, prime_11, prime_17⟩

theorem prime_1627771 : Nat.Prime 1627771 :=
  prime_of_certificate 3 [2, 3, 5, 29, 1871] (by decide +kernel)
    ⟨Nat.prime_two, prime_3, prime_5, prime_29, prime_1871⟩

theorem prime_297159362677 : Nat.Prime 297159362677 :=
  prime_of_certificate 2 [2, 2, 3, 3, 11, 461, 1627771] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_11, prime_461, prime_1627771⟩

theorem prime_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 :=
  prime_of_certificate 2 [2, 293, 305873, 545358713, 297159362677] (by decide +kernel)
    ⟨Nat.prime_two, prime_293, prime_305873, prime_545358713, prime_297159362677⟩

theorem prime_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 :=
  prime_of_certificate 2 [2, 2, 3, 3, 3, 109, 29047611873442575647497758179] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_3, prime_109, prime_29047611873442575647497758179⟩

/-- The order of secp256k1's generator is prime. -/
theorem prime_n : Nat.Prime 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 :=
  prime_of_certificate 7 [2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189] (by decide +kernel)
    ⟨Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_149, prime_631, prime_107361793816595537, prime_174723607534414371449, prime_341948486974166000522343609283189⟩

end Checker.Primes

import AppendixJ.ClaspProofNodes03

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw212 : Step := (.save (.add (.add (.add (.scale w1 (.add (.mul (.x 0) jet29) (.mul (.x 4) jet23))) (.scale w1 (.add (.mul (.x 1) jet41) (.mul (.x 3) jet38)))) (.scale w0 (.add (.mul (.x 3) jet39) (.mul (.x 5) jet41)))) (.add (.scale w1 jet202) (.scale w1 jet78))))
def data212 : Step.Table :=
  [(0,[]),
   (1,[(64,coef320)]),
   (2,[(2,coef1760),(128,coef1761),(4097,coef1762),(8192,coef1763),(262208,coef1764),
     (524288,coef347),(16777217,coef1765),(16781312,coef1766),(33554432,coef1767),(1073741825,coef1768),
     (1073745920,coef1769),(1090519040,coef1770),(2147483648,coef1771),(68719476737,w44),(68719480832,coef324)]),
   (3,[(66,coef1772),(192,coef1773),(4161,coef1774),(8256,coef1775),(262146,coef1053),
     (262272,coef1776),(266241,coef1777),(270336,coef1778),(524352,coef1779),(786432,coef140),
     (16777281,coef1780),(16781376,coef1781),(17039361,coef1782),(17043456,coef1783),(33554496,coef1784),
     (33816576,coef1785),(1073741889,coef1786),(1073745984,coef1787),(1074003969,coef1788),(1074008064,coef1789),
     (1090519104,coef1790),(1090781184,coef1791),(2147483712,coef1792),(2147745792,coef1793),(68719476801,coef1794),
     (68719480896,coef1795),(68719738881,coef719),(68719742976,w44),(68736254016,coef1796),(68736516096,coef721),
     (69793218624,coef1797),(69793480704,coef62),(137438953536,coef1798)])]
def raw213 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.mul (.x 0) jet41) (.mul (.x 3) jet23))) (.scale w0 (.add (.mul (.x 1) jet29) (.mul (.x 4) jet38)))) (.scale w11 (.add (.mul (.x 1) jet40) (.mul (.x 6) jet38)))) (.scale w11 (.add (.mul (.x 3) jet14) (.mul (.x 8) jet41)))) (.scale w46 jet89)))
def data213 : Step.Table :=
  [(0,[]),
   (1,[(64,w38)]),
   (2,[(4097,coef326),(8192,coef845),(16777217,coef326),(16781312,coef7),(33554432,coef991),
     (1073741825,coef867),(1073745920,coef1799),(1090519040,w46),(2147483648,coef867)]),
   (3,[(4161,coef1800),(8256,coef1801),(266241,coef1182),(270336,coef452),(16781376,coef1802),
     (17039361,coef1182),(17043456,coef1803),(33554496,coef1804),(33816576,coef1805),(1073741889,coef299),
     (1073745984,coef1806),(1074003969,coef1807),(1074008064,coef1808),(1090519104,coef1809),(1090781184,coef1810),
     (2147483712,coef1811),(2147745792,coef1812),(68719476801,coef887),(68719480896,coef1813),(68719738881,coef889),
     (68719742976,coef890),(68736254016,coef1813),(68736516096,coef892),(69793218624,coef1814),(69793480704,coef894),
     (137438953536,coef895)])]
def raw214 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 1) jet38) (.mul (.x 1) jet38))) (.scale w4 (.add (.mul (.x 2) jet44) (.mul (.x 2) jet44)))) (.scale w5 (.add (.mul (.x 2) jet29) (.mul (.x 4) jet44)))) (.scale w6 (.add (.mul (.x 3) jet35) (.mul (.x 7) jet41)))) (.scale w7 (.add (.mul (.x 4) jet29) (.mul (.x 4) jet29)))) (.scale w8 (.add (.mul (.x 4) jet40) (.mul (.x 6) jet29)))) (.scale w9 (.add (.mul (.x 6) jet40) (.mul (.x 6) jet40)))) (.zero)))
def data214 : Step.Table :=
  [(0,[]),
   (1,[(4096,w0)]),
   (2,[(65,w16),(4160,coef141),(1073741888,w16),(68719476800,coef48)])]
def raw215 : Step := (.save (.add (.add (.scale w0 (.add (.mul (.x 1) jet40) (.mul (.x 6) jet38))) (.scale w0 (.add (.mul (.x 5) jet40) (.mul (.x 6) jet39)))) (.zero)))
def data215 : Step.Table :=
  [(0,[]),
   (1,[(64,w0)]),
   (2,[(128,coef141),(1073745920,w0)]),
   (3,[(66,coef1815),(192,coef1816),(4161,coef1817),(8256,coef1818),(262272,coef1819),
     (16777281,coef1820),(16781376,coef1821),(33554496,coef1822),(1073741889,coef1823),(1073745984,coef1824),
     (1074003969,coef1228),(1074008064,coef1825),(1090519104,coef1826),(1090781184,coef845),(2147483712,coef1827),
     (2147745792,coef292),(68719480896,coef205),(68736254016,coef56),(69793218624,coef234)])]
def raw216 : Step := (.save (.add (.add (.add (.mul (.x 3) jet206) (.mul jet20 jet41)) (.add (.mul (.x 4) jet208) (.mul jet2 jet29))) (.add (.mul (.x 5) jet90) (.mul jet23 jet39))))
def raw217 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet203) (.mul jet38 jet23)) (.add (.mul (.x 1) jet90) (.mul jet23 jet38)))) (.scale w1 (.add (.add (.mul (.x 0) jet79) (.mul jet39 jet23)) (.add (.mul (.x 5) jet90) (.mul jet23 jet39))))) (.scale w2 (.add (.add (.mul (.x 1) jet136) (.mul jet14 jet38)) (.add (.mul (.x 8) jet203) (.mul jet38 jet14))))) (.scale w3 (.add (.add (.mul (.x 3) jet125) (.mul jet40 jet41)) (.add (.mul (.x 6) jet127) (.mul jet41 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet136) (.mul jet14 jet39)) (.add (.mul (.x 8) jet79) (.mul jet39 jet14))))))) (.scale negOne raw216)))
def data217 : Step.Table :=
  [(0,[]),
   (1,[(64,coef775)]),
   (2,[(2,coef56),(128,coef1828),(4097,coef1829),(8192,coef1830),(262208,coef70),
     (524288,coef138),(16777217,coef1831),(16781312,coef1832),(33554432,coef1833),(1073741825,coef1834),
     (1073745920,coef1835),(1090519040,coef1836),(2147483648,coef1837),(68719476737,coef355),(68719480832,w41),
     (68736253952,coef1838),(69793218560,coef1839),(137438953472,coef1840)]),
   (3,[(66,coef1841),(192,coef1842),(4161,coef1843),(8256,coef1844),(262146,coef1845),
     (262272,coef1846),(266241,coef1847),(270336,coef1848),(524352,coef1849),(786432,coef836),
     (16777281,coef1850),(16781376,coef1851),(17039361,coef1852),(17043456,coef1853),(33554496,coef1854),
     (33816576,coef1855),(1073741889,coef1856),(1073745984,coef1857),(1074003969,coef1858),(1074008064,coef1859),
     (1090519104,coef1860),(1090781184,coef1861),(2147483712,coef1862),(2147745792,coef1863),(68719476801,coef1864),
     (68719480896,coef1865),(68719738881,coef1866),(68719742976,coef1867),(68736254016,coef1868),(68736516096,coef1869),
     (69793218624,coef1870),(69793480704,coef1871),(137438953536,coef1872),(137439215616,coef85)])]
def raw218 : Step := (.save (.add (.add (.add (.mul (.x 3) jet138) (.mul jet13 jet41)) (.add (.mul (.x 4) jet140) (.mul jet7 jet29))) (.add (.mul (.x 5) jet136) (.mul jet14 jet39))))
def raw219 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet79) (.mul jet39 jet23)) (.add (.mul (.x 5) jet90) (.mul jet23 jet39)))) (.scale w1 (.add (.add (.mul (.x 2) jet92) (.mul jet35 jet44)) (.add (.mul (.x 7) jet94) (.mul jet44 jet35))))) (.scale w3 (.add (.add (.mul (.x 3) jet125) (.mul jet40 jet41)) (.add (.mul (.x 6) jet127) (.mul jet41 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet136) (.mul jet14 jet39)) (.add (.mul (.x 8) jet79) (.mul jet39 jet14))))))) (.scale negOne raw218)))
def data219 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef991),(128,coef1873),(4097,coef1874),(8192,coef1875),(262208,coef319),
     (16777217,coef1876),(16781312,coef1877),(33554432,coef1878),(1073741825,coef991),(1073745920,coef1879),
     (1090519040,coef1880),(2147483648,coef1881)]),
   (3,[(66,coef1882),(192,coef1883),(4161,coef1884),(8256,coef1885),(262146,coef1886),
     (262272,coef1887),(266241,coef1888),(270336,coef1889),(524352,coef1890),(786432,w45),
     (16777281,coef1891),(16781376,coef1892),(17039361,coef1893),(17043456,coef1894),(33554496,coef1895),
     (33816576,coef1896),(1073741889,coef1897),(1073745984,coef1898),(1074003969,coef1899),(1074008064,coef1900),
     (1090519104,coef1901),(1090781184,coef1902),(2147483712,coef1903),(2147745792,coef1904),(68719476801,coef1905),
     (68719480896,coef1906),(68719738881,coef1907),(68719742976,coef1908),(68736254016,coef1909),(68736516096,coef1122),
     (69793218624,coef1910),(69793480704,coef1911),(137438953536,coef1912)])]
def raw220 : Step := (.save (.add (.add (.mul (.x 3) jet146) (.mul (.x 4) jet32)) (.mul (.x 5) jet89)))
def raw221 : Step := (.save (.add (.add (.add (.mul (.x 6) jet193) (.mul jet21 jet12)) (.add (.mul (.x 7) jet184) (.mul jet3 jet21))) (.add (.mul (.x 8) jet186) (.mul jet35 jet13))))
def raw222 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet170) (.mul jet1 jet9)) (.add (.mul (.x 5) jet155) (.mul jet19 jet8)))) (.scale w40 (.add (.add (.mul (.x 2) jet179) (.mul jet4 jet10)) (.add (.mul (.x 2) jet179) (.mul jet4 jet10))))) (.scale w41 (.add (.add (.mul (.x 2) jet154) (.mul jet28 jet10)) (.add (.mul (.x 4) jet179) (.mul jet4 jet11))))) (.scale w42 (.add (.add (.mul (.x 4) jet154) (.mul jet28 jet11)) (.add (.mul (.x 4) jet154) (.mul jet28 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet156) (.mul jet5 jet11)) (.add (.mul (.x 6) jet154) (.mul jet28 jet12))))) (.scale w43 (.add (.add (.mul (.x 6) jet156) (.mul jet5 jet12)) (.add (.mul (.x 6) jet156) (.mul jet5 jet12))))) (.scale w2 (.add (.add (.mul (.x 7) jet184) (.mul jet3 jet21)) (.add (.mul (.x 7) jet184) (.mul jet3 jet21))))) (.scale negOne (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet186) (.mul jet35 jet20)) (.add (.mul (.x 7) jet188) (.mul jet23 jet21)))) (.scale w2 (.add (.add (.mul (.x 1) jet108) (.mul jet40 jet9)) (.add (.mul (.x 6) jet102) (.mul jet38 jet12))))) (.scale w0 (.add (.add (.mul (.x 7) jet110) (.mul jet14 jet21)) (.add (.mul (.x 8) jet186) (.mul jet35 jet13))))))) (.scale negOne raw221)))
def data222 : Step.Table :=
  [(0,[]),
   (1,[(64,coef565)]),
   (2,[(2,coef856),(128,coef1913),(4097,coef1914),(8192,coef1915),(262208,coef1916),
     (524288,coef615),(16777217,coef1917),(16781312,coef1918),(33554432,coef1919),(1073741825,coef1920),
     (1073745920,coef1921),(1090519040,coef1922),(2147483648,coef1923),(68719476737,coef324),(68719480832,coef577),
     (68736253952,coef433),(69793218560,coef1657),(137438953472,coef1658)])]
def raw223 : Step := (.save (.add (.add (.mul (.x 3) jet109) (.mul (.x 4) jet66)) (.mul (.x 5) jet120)))
def raw224 : Step := (.save (.add (.add (.add (.add (.scale w47 (.wrap raw219)) (.scale w47 raw220)) (.scale w47 (.wrap raw222))) raw223) (.wrap raw217)))
def data224 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1924)]),
   (2,[(2,coef1925),(128,coef1926),(4097,coef1927),(8192,coef1928),(262208,coef1929),
     (524288,coef1124),(16777217,coef1930),(16781312,coef1931),(33554432,coef1932),(1073741825,coef1933),
     (1073745920,coef1934),(1090519040,coef1935),(2147483648,coef1936),(68719476737,coef59),(68719480832,w66),
     (68736253952,w66),(69793218560,coef355),(137438953472,coef963)]),
   (3,[(66,coef1937),(192,coef1938),(4161,coef1939),(8256,coef1940),(262146,coef340),
     (262272,coef1941),(266241,coef1942),(270336,coef1943),(524352,coef1944),(16777281,coef1945),
     (16781376,coef1946),(17039361,coef1947),(17043456,coef1948),(33554496,coef1949),(33816576,coef1950),
     (1073741889,coef1951),(1073745984,coef1952),(1074003969,coef1953),(1074008064,coef1954),(1090519104,coef1955),
     (1090781184,coef1956),(2147483712,coef1957),(2147745792,coef1958),(68719476801,coef1959),(68719480896,coef1960),
     (68719738881,coef1961),(68719742976,coef1962),(68736254016,coef1963),(68736516096,coef1964),(69793218624,coef1965),
     (69793480704,coef1966),(137438953536,coef1967),(137439215616,w52)])]
def raw225 : Step := (.save (.add (.add (.add (.scale w1 (.add (.mul (.x 0) jet11) (.mul (.x 4) jet20))) (.scale w1 (.add (.mul (.x 1) jet22) (.mul (.x 3) jet9)))) (.scale w0 (.add (.mul (.x 3) jet8) (.mul (.x 5) jet22)))) (.add (.scale w1 jet101) (.scale w1 jet97))))
def data225 : Step.Table :=
  [(0,[]),
   (1,[(1,coef64),(4096,w47),(16777216,coef1193),(1073741824,coef64)]),
   (2,[(65,coef1968),(4160,coef1969),(262145,coef583),(266240,coef1970),(16777280,coef1971),
     (17039360,coef1972),(1073741888,coef309),(1074003968,coef1973),(68719476800,coef1974)])]
def raw226 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.mul (.x 0) jet22) (.mul (.x 3) jet20))) (.scale w10 (.add (.mul (.x 1) jet12) (.mul (.x 6) jet9)))) (.scale w0 (.add (.mul (.x 2) jet8) (.mul (.x 5) jet10)))) (.scale w10 (.add (.mul (.x 3) jet13) (.mul (.x 8) jet22)))) (.scale w45 jet146)))
def data226 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef649),(16777216,coef649)]),
   (2,[(4160,coef687),(266240,coef1461),(16777280,coef373),(17039360,coef1461),(1074003968,coef1975),
     (68719476800,coef1976)])]
def raw227 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.mul (.x 0) jet13) (.mul (.x 8) jet20))) (.scale w34 (.add (.mul (.x 2) jet10) (.mul (.x 2) jet10)))) (.scale w35 (.add (.mul (.x 2) jet12) (.mul (.x 6) jet10)))) (.scale w2 (.add (.mul (.x 3) jet22) (.mul (.x 3) jet22)))) (.scale w36 (.add (.mul (.x 4) jet11) (.mul (.x 4) jet11)))) (.scale w30 (.add (.mul (.x 4) jet12) (.mul (.x 6) jet11)))) (.scale w37 (.add (.mul (.x 6) jet12) (.mul (.x 6) jet12)))) (.zero)))
def data227 : Step.Table :=
  [(0,[]),
   (1,[(64,coef320)]),
   (2,[(2,coef677),(128,coef1977),(4097,coef1978),(8192,coef1979),(262208,coef1764),
     (524288,coef347),(16777217,coef1980),(16781312,coef689),(33554432,coef1981),(1073741825,coef693),
     (1073745920,coef1982),(1090519040,coef1983),(2147483648,coef1984),(68719476737,w44),(68719480832,coef324)]),
   (3,[(66,coef1985),(192,coef1773),(4161,coef1986),(8256,coef1987),(262272,coef1988),
     (266241,coef1989),(270336,coef1990),(524352,coef1245),(786432,coef140),(16777281,coef1991),
     (16781376,coef1992),(17039361,coef1993),(17043456,coef1994),(33554496,coef1784),(33816576,coef1995),
     (1073741889,coef1996),(1073745984,coef1997),(1074003969,coef1998),(1074008064,coef1999),(1090519104,coef2000),
     (1090781184,coef714),(2147483712,coef2001),(2147745792,coef2002),(68719476801,coef2003),(68719480896,coef2004),
     (68719738881,coef719),(68719742976,w44),(68736254016,coef1046),(68736516096,coef721),(69793218624,coef2005),
     (69793480704,coef62),(137438953536,coef62)])]
def raw228 : Step := (.save (.add (.add (.add (.mul (.x 3) raw226) (.mul jet10 jet22)) (.add (.mul (.x 4) jet179) (.mul jet4 jet11))) (.add (.mul (.x 5) jet103) (.mul jet44 jet8))))
def raw229 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.mul (.x 2) raw225) (.mul jet22 jet10)) (.add (.mul (.x 3) raw226) (.mul jet10 jet22)))) (.scale w24 (.add (.add (.mul (.x 2) jet193) (.mul jet21 jet10)) (.add (.mul (.x 7) raw226) (.mul jet10 jet21))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) raw227) (.mul jet41 jet20)) (.add (.mul (.x 3) jet188) (.mul jet23 jet22)))) (.scale w10 (.add (.add (.mul (.x 1) jet108) (.mul jet40 jet9)) (.add (.mul (.x 6) jet102) (.mul jet38 jet12))))) (.scale w0 (.add (.add (.mul (.x 2) jet98) (.mul jet39 jet10)) (.add (.mul (.x 5) jet103) (.mul jet44 jet8))))) (.scale w10 (.add (.add (.mul (.x 3) jet110) (.mul jet14 jet22)) (.add (.mul (.x 8) raw227) (.mul jet41 jet13))))))) (.scale negOne raw228)))
def data229 : Step.Table :=
  [(0,[]),
   (1,[(64,coef2006)]),
   (2,[(2,coef2007),(128,coef2008),(4097,coef2009),(8192,coef2010),(262208,coef2011),
     (524288,coef2012),(16777217,coef2013),(16781312,coef2014),(33554432,coef2015),(1073741825,coef2016),
     (1073745920,coef2017),(1090519040,coef2018),(2147483648,coef2019),(68719476737,coef2020),(68719480832,coef2021),
     (68736253952,coef2022),(69793218560,coef57),(137438953472,coef59)])]
def raw230 : Step := (.save (.add (.add (.add (.scale w59 (.wrap raw222)) (.scale w61 (.wrap raw229))) (.scale w58 raw223)) (.scale w59 (.wrap raw219))))
def data230 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef2023),(128,coef2024),(4097,coef2025),(8192,coef2026),(262208,coef2027),
     (524288,coef1460),(16777217,coef2028),(16781312,coef2029),(33554432,coef2030),(1073741825,coef2031),
     (1073745920,coef2032),(1090519040,coef2033),(2147483648,coef2034)]),
   (3,[(66,coef2035),(192,coef2036),(4161,coef2037),(8256,coef2038),(262146,coef2039),
     (262272,coef2040),(266241,coef2041),(270336,coef2042),(524352,coef2043),(786432,coef898),
     (16777281,coef2044),(16781376,coef2045),(17039361,coef2046),(17043456,coef2047),(33554496,coef2048),
     (33816576,coef2049),(1073741889,coef2050),(1073745984,coef2051),(1074003969,coef2052),(1074008064,coef2053),
     (1090519104,coef2054),(1090781184,coef2055),(2147483712,coef2056),(2147745792,coef2057),(68719476801,coef2058),
     (68719480896,coef2059),(68719738881,coef2060),(68719742976,coef839),(68736254016,coef2061),(68736516096,coef2062),
     (69793218624,coef2063),(69793480704,coef2064),(137438953536,coef2065)])]
def raw231 : Step := (.save (.add (.add (.scale w47 raw217) (.scale w1 raw224)) (.scale w44 raw230)))
def data231 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1644)]),
   (2,[(2,coef991),(128,coef2066),(4097,coef2067),(8192,coef2068),(262208,coef2069),
     (524288,coef615),(16777217,coef2070),(16781312,coef2071),(33554432,coef2072),(1073741825,coef2073),
     (1073745920,coef2074),(1090519040,coef2075),(2147483648,coef2076),(68719476737,coef338),(68719480832,coef1656),
     (68736253952,w39),(69793218560,coef71),(137438953472,coef578)]),
   (3,[(66,coef2077),(192,coef2078),(4161,coef2079),(8256,coef2080),(262146,coef1536),
     (262272,coef2081),(266241,coef2082),(270336,coef2083),(524352,coef2084),(786432,coef836),
     (16777281,coef2085),(16781376,coef2086),(17039361,coef2087),(17043456,coef2088),(33554496,coef2089),
     (33816576,coef2090),(1073741889,coef2091),(1073745984,coef2092),(1074003969,coef2093),(1074008064,coef2094),
     (1090519104,coef2095),(1090781184,coef2096),(2147483712,coef2097),(2147745792,coef2098),(68719476801,coef2099),
     (68719480896,coef2100),(68719738881,coef2101),(68719742976,coef2102),(68736254016,coef56),(68736516096,coef2103),
     (69793218624,coef2104),(69793480704,coef815),(137438953536,coef2105),(137439215616,coef85)])]
def raw232 : Step := (.wrap (.add (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) raw212) (.mul jet22 jet23)) (.add (.mul (.x 3) jet206) (.mul jet20 jet41)))) (.scale w0 (.add (.add (.mul (.x 1) raw213) (.mul jet11 jet38)) (.add (.mul (.x 4) raw214) (.mul jet9 jet29))))) (.scale w11 (.add (.add (.mul (.x 1) raw215) (.mul jet12 jet38)) (.add (.mul (.x 6) raw214) (.mul jet9 jet40))))) (.scale w11 (.add (.add (.mul (.x 3) jet138) (.mul jet13 jet41)) (.add (.mul (.x 8) raw212) (.mul jet22 jet14))))) (.scale w46 raw231)))
def data232 : Step.Table :=
  [(0,[]),
   (1,[(64,coef230)]),
   (2,[(128,coef2106),(4097,coef2107),(8192,coef2108),(16777217,coef2107),(16781312,coef2109),
     (33554432,coef2110),(1073741825,coef867),(1073745920,coef2111),(1090519040,coef2112),(2147483648,coef867)]),
   (3,[(66,coef2113),(192,coef2114),(4161,coef2115),(8256,coef2116),(262272,coef2117),
     (266241,coef2118),(270336,coef2119),(16777281,coef2120),(16781376,coef2121),(17039361,coef2118),
     (17043456,coef2122),(33554496,coef2123),(33816576,coef2124),(1073741889,coef2125),(1073745984,coef2126),
     (1074003969,coef2127),(1074008064,coef2128),(1090519104,coef2129),(1090781184,coef2130),(2147483712,coef2131),
     (2147745792,coef2132),(68719476801,coef2133),(68719480896,coef2134),(68719738881,coef2135),(68719742976,coef2136),
     (68736254016,coef2137),(68736516096,coef2138),(69793218624,coef2139),(69793480704,coef2140),(137438953536,coef2141)])]
def raw233 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.mul (.x 0) jet14) (.mul (.x 8) jet23))) (.scale w13 (.add (.mul (.x 2) jet44) (.mul (.x 2) jet44)))) (.scale w5 (.add (.mul (.x 2) jet29) (.mul (.x 4) jet44)))) (.scale w14 (.add (.mul (.x 2) jet40) (.mul (.x 6) jet44)))) (.scale w15 (.add (.mul (.x 4) jet29) (.mul (.x 4) jet29)))) (.scale w1 (.add (.mul (.x 5) jet39) (.mul (.x 5) jet39)))) (.scale w16 (.add (.mul (.x 6) jet40) (.mul (.x 6) jet40)))) (.zero)))
def data233 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef227),(4160,coef1971),(262145,coef583),(16777280,coef2142),(17039360,coef181),
     (1073741888,coef227),(1074003968,w38),(68719476800,coef204)])]
def raw234 : Step := (.save (.add (.zero) (.scale w1 jet205)))
def data234 : Step.Table :=
  [(0,[]),
   (1,[(1,w1)]),
   (2,[])]
def raw235 : Step := (.save (.add (.add (.add (.add (.scale w22 (.add (.mul (.x 0) jet29) (.mul (.x 4) jet23))) (.scale w22 (.add (.mul (.x 1) jet35) (.mul (.x 7) jet38)))) (.scale w0 (.add (.mul (.x 2) jet14) (.mul (.x 8) jet44)))) (.scale w23 (.add (.mul (.x 5) jet35) (.mul (.x 7) jet39)))) (.scale w48 jet202)))
def data235 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(128,coef139),(4097,coef723),(8192,coef724),(16777217,coef723),(16781312,w66),
     (33554432,coef728),(1073745920,coef1041),(1090519040,coef1041),(2147483648,coef1275)])]
def raw236 : Step := (.save (.add (.add (.scale w24 (.add (.mul (.x 0) jet29) (.mul (.x 4) jet23))) (.scale w0 (.add (.mul (.x 4) jet14) (.mul (.x 8) jet29)))) (.zero)))
def data236 : Step.Table :=
  [(0,[]),
   (1,[(64,coef7)]),
   (2,[(128,coef227),(1073741825,coef398),(1073745920,coef515),(1090519040,coef69),(2147483648,coef398)]),
   (3,[(66,coef2143),(192,coef2144),(4161,coef2145),(8256,coef2146),(262272,coef2147),
     (524352,coef867),(16777281,coef2148),(16781376,coef2149),(33554496,coef2150),(1073741889,coef2151),
     (1073745984,coef2152),(1074003969,coef410),(1074008064,coef369),(1090519104,coef2153),(1090781184,coef412),
     (2147483712,coef2154),(2147745792,coef2155),(68719476801,coef1183),(68719480896,w50),(68736254016,w46),
     (69793218624,coef2156)])]
def raw237 : Step := (.save (.add (.add (.add (.scale w2 (.add (.mul (.x 0) jet35) (.mul (.x 7) jet23))) (.scale w2 (.add (.mul (.x 1) jet40) (.mul (.x 6) jet38)))) (.scale w0 (.add (.mul (.x 7) jet14) (.mul (.x 8) jet35)))) (.add (.scale w47 jet89) (.scale w1 jet120))))
def data237 : Step.Table :=
  [(0,[]),
   (1,[(64,coef521)]),
   (2,[(2,coef306),(128,coef2157),(4097,coef523),(8192,coef524),(262208,coef525),
     (524288,coef138),(16777217,coef2158),(16781312,coef2159),(33554432,coef2160),(1073741825,coef2161),
     (1073745920,coef2162),(1090519040,coef2163),(2147483648,coef2164),(68719476737,coef355),(68719480832,w39)]),
   (3,[(262146,coef326),(262272,coef327),(266241,coef328),(270336,coef329),(524352,coef330),
     (16777281,coef68),(16781376,coef549),(17039361,coef331),(17043456,coef1876),(33554496,w35),
     (33816576,coef2165),(1073741889,coef2166),(1073745984,coef2167),(1074003969,coef2168),(1074008064,coef2169),
     (1090519104,coef2170),(1090781184,coef2171),(2147483712,coef2172),(2147745792,coef2173),(68719476801,coef1520),
     (68719480896,coef2174),(68719738881,coef549),(68719742976,coef550),(68736254016,coef2175),(68736516096,coef552),
     (69793218624,coef553),(69793480704,coef554),(137438953536,coef2176)])]
def raw238 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 0) jet35) (.mul (.x 7) jet23))) (.scale w1 (.add (.mul (.x 1) jet40) (.mul (.x 6) jet38)))) (.scale w1 (.add (.mul (.x 3) jet14) (.mul (.x 8) jet41)))) (.scale w1 (.add (.mul (.x 5) jet40) (.mul (.x 6) jet39)))) (.scale w1 jet89)))
def data238 : Step.Table :=
  [(0,[]),
   (1,[(64,coef423)]),
   (2,[(2,coef7),(128,coef62),(4097,coef2177),(8192,coef2178),(262208,coef325),
     (524288,coef138),(16777217,coef1519),(16781312,coef52),(33554432,coef2179),(1073741825,coef2180),
     (1073745920,coef2181),(1090519040,coef2182),(2147483648,coef2183),(68719476737,coef59),(68719480832,coef433)]),
   (3,[(66,coef2184),(192,coef841),(4161,coef2185),(8256,coef2186),(262146,coef369),
     (262272,coef844),(266241,coef1825),(270336,coef794),(16777281,coef2187),(16781376,coef2188),
     (17039361,coef2189),(17043456,coef2190),(33554496,coef2191),(33816576,coef67),(1073741889,coef2192),
     (1073745984,coef2193),(1074003969,w38),(1074008064,coef2194),(1090519104,coef2195),(1090781184,coef2194),
     (2147483712,coef2196),(2147745792,coef807),(68719476801,coef1715),(68719480896,coef2197),(68719738881,coef810),
     (68719742976,coef811),(68736254016,coef2198),(68736516096,coef813),(69793218624,coef2199),(69793480704,coef815),
     (137438953536,coef2200)])]
def raw239 : Step := (.save (.add (.add (.add (.add (.scale w25 (.add (.mul (.x 0) jet29) (.mul (.x 4) jet23))) (.scale w24 (.add (.mul (.x 0) jet40) (.mul (.x 6) jet23)))) (.scale w25 (.add (.mul (.x 1) jet35) (.mul (.x 7) jet38)))) (.scale w26 (.add (.mul (.x 5) jet35) (.mul (.x 7) jet39)))) (.scale w49 jet202)))
def data239 : Step.Table :=
  [(0,[]),
   (1,[(64,coef58)]),
   (2,[(128,w44),(4097,coef160),(8192,coef161),(16777217,coef160),(16781312,w69),
     (33554432,coef1081),(1073741825,w24),(1073745920,coef163),(1090519040,coef249),(2147483648,coef381)]),
   (3,[(66,coef2201),(192,coef2202),(4161,coef2203),(8256,coef2204),(262272,coef391),
     (266241,coef169),(270336,coef163),(524352,coef302),(16777281,coef2205),(16781376,coef2206),
     (17039361,coef169),(17043456,coef172),(33554496,coef2207),(33816576,coef174),(1073741889,coef2208),
     (1073745984,coef2209),(1074003969,coef176),(1074008064,coef177),(1090519104,coef2210),(1090781184,coef179),
     (2147483712,coef2211),(2147745792,coef181),(68719476801,coef113),(68719480896,coef2212),(68736254016,coef2213),
     (69793218624,coef2214)])]
def raw240 : Step := (.save (.add (.add (.add (.mul (.x 0) raw214) (.mul jet9 jet23)) (.add (.mul (.x 1) raw234) (.mul jet19 jet38))) (.add (.mul (.x 2) jet203) (.mul jet38 jet44))))
def raw241 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) raw234) (.mul jet19 jet38)) (.add (.mul (.x 1) raw234) (.mul jet19 jet38)))) (.scale w4 (.add (.add (.mul (.x 2) raw235) (.mul jet4 jet44)) (.add (.mul (.x 2) raw235) (.mul jet4 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) raw236) (.mul jet28 jet44)) (.add (.mul (.x 4) raw235) (.mul jet4 jet29))))) (.scale w6 (.add (.add (.mul (.x 3) raw237) (.mul jet3 jet41)) (.add (.mul (.x 7) raw238) (.mul jet6 jet35))))) (.scale w7 (.add (.add (.mul (.x 4) raw236) (.mul jet28 jet29)) (.add (.mul (.x 4) raw236) (.mul jet28 jet29))))) (.scale w8 (.add (.add (.mul (.x 4) raw239) (.mul jet5 jet29)) (.add (.mul (.x 6) raw236) (.mul jet28 jet40))))) (.scale w9 (.add (.add (.mul (.x 6) raw239) (.mul jet5 jet40)) (.add (.mul (.x 6) raw239) (.mul jet5 jet40))))))) (.scale negOne raw240)))
def raw242 : Step := (.save (.scale w47 raw241))
def raw243 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.mul (.x 0) jet41) (.mul (.x 3) jet23))) (.scale w10 (.add (.mul (.x 1) jet40) (.mul (.x 6) jet38)))) (.scale w0 (.add (.mul (.x 2) jet39) (.mul (.x 5) jet44)))) (.scale w10 (.add (.mul (.x 3) jet14) (.mul (.x 8) jet41)))) (.scale w45 jet89)))
def data243 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4097,coef321),(8192,coef2027),(16777217,coef321),(16781312,coef138),(33554432,coef1136),
     (1073745920,coef321),(1090519040,coef321)])]
def raw244 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.mul (.x 1) jet14) (.mul (.x 8) jet38))) (.scale w2 (.add (.mul (.x 2) jet41) (.mul (.x 3) jet44)))) (.scale w3 (.add (.mul (.x 3) jet40) (.mul (.x 6) jet41)))) (.scale w1 (.add (.mul (.x 5) jet14) (.mul (.x 8) jet39)))) (.scale w44 jet124)))
def data244 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef62),(4160,coef386),(262145,coef387),(266240,coef388),(16777280,coef2215),
     (17039360,coef217),(1073741888,coef375),(1074003968,coef56),(68719476800,coef43)])]
def raw245 : Step := (.save (.add (.add (.add (.mul (.x 0) raw233) (.mul jet8 jet23)) (.add (.mul (.x 1) raw244) (.mul jet1 jet38))) (.add (.mul (.x 2) jet79) (.mul jet39 jet44))))
def raw246 : Step := (.save (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet138) (.mul jet13 jet38)) (.add (.mul (.x 8) raw214) (.mul jet9 jet14)))) (.scale w2 (.add (.add (.mul (.x 2) raw212) (.mul jet22 jet44)) (.add (.mul (.x 3) raw243) (.mul jet10 jet41))))) (.scale w3 (.add (.add (.mul (.x 3) raw215) (.mul jet12 jet41)) (.add (.mul (.x 6) raw212) (.mul jet22 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet138) (.mul jet13 jet39)) (.add (.mul (.x 8) raw233) (.mul jet8 jet14))))) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet140) (.mul jet7 jet23)) (.add (.mul (.x 8) jet208) (.mul jet2 jet14)))) (.scale w13 (.add (.add (.mul (.x 2) raw235) (.mul jet4 jet44)) (.add (.mul (.x 2) raw235) (.mul jet4 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) raw236) (.mul jet28 jet44)) (.add (.mul (.x 4) raw235) (.mul jet4 jet29))))) (.scale w14 (.add (.add (.mul (.x 2) raw239) (.mul jet5 jet44)) (.add (.mul (.x 6) raw235) (.mul jet4 jet40))))) (.scale w15 (.add (.add (.mul (.x 4) raw236) (.mul jet28 jet29)) (.add (.mul (.x 4) raw236) (.mul jet28 jet29))))) (.scale w1 (.add (.add (.mul (.x 5) raw244) (.mul jet1 jet39)) (.add (.mul (.x 5) raw244) (.mul jet1 jet39))))) (.scale w16 (.add (.add (.mul (.x 6) raw239) (.mul jet5 jet40)) (.add (.mul (.x 6) raw239) (.mul jet5 jet40))))))) (.scale negOne raw245)))
def raw247 : Step := (.save (.scale w53 raw246))
def data247 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef176),(4160,coef2216),(262145,coef2217),(266240,coef1566),(16777280,coef2218),
     (1073741888,coef2219),(68719476800,coef2220)])]
def raw248 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) raw214) (.mul jet9 jet23)) (.add (.mul (.x 1) jet206) (.mul jet20 jet38)))) (.scale w1 (.add (.add (.mul (.x 0) raw233) (.mul jet8 jet23)) (.add (.mul (.x 5) jet206) (.mul jet20 jet39))))) (.scale w2 (.add (.add (.mul (.x 1) jet138) (.mul jet13 jet38)) (.add (.mul (.x 8) raw214) (.mul jet9 jet14))))) (.scale w3 (.add (.add (.mul (.x 3) raw215) (.mul jet12 jet41)) (.add (.mul (.x 6) raw212) (.mul jet22 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet138) (.mul jet13 jet39)) (.add (.mul (.x 8) raw233) (.mul jet8 jet14))))) (.add (.scale w1 raw242) (.scale w44 raw247))))
def data248 : Step.Table :=
  [(0,[]),
   (1,[(1,coef169),(4096,coef2221)]),
   (2,[(65,coef2222),(4160,coef2223),(262145,coef2224),(266240,coef2225),(16777280,coef2226),
     (17039360,coef2227),(1073741888,coef719),(1074003968,coef1925),(68719476800,coef2228)])]
def raw249 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.mul (.x 0) jet29) (.mul (.x 4) jet23))) (.scale w2 (.add (.mul (.x 1) jet41) (.mul (.x 3) jet38)))) (.scale w1 (.add (.mul (.x 4) jet14) (.mul (.x 8) jet29)))) (.scale w1 (.add (.mul (.x 5) jet35) (.mul (.x 7) jet39)))) (.scale w47 jet202)))
def data249 : Step.Table :=
  [(0,[]),
   (1,[(64,coef57)]),
   (2,[(2,coef397),(4097,coef1834),(8192,coef2229),(262208,coef1520),(524288,w45),
     (16777217,coef2230),(16781312,coef54),(33554432,coef2231),(1073741825,coef2232),(1073745920,coef2233),
     (1090519040,coef2234),(2147483648,coef2235),(68719476737,w35),(68719480832,coef338)]),
   (3,[(66,coef2236),(4161,coef2166),(8256,coef339),(262146,coef675),(266241,coef33),
     (270336,coef383),(16777281,coef2237),(16781376,coef2238),(17039361,coef2239),(17043456,coef1582),
     (33554496,coef2240),(33816576,coef308),(1073741889,coef1800),(1073745984,coef2241),(1074003969,coef867),
     (1074008064,coef2242),(1090519104,coef2243),(1090781184,w46),(2147483712,coef2236),(2147745792,coef679),
     (68719476801,coef2244),(68719480896,coef808),(68736254016,coef373),(69793218624,coef2244)])]
def raw250 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) raw233) (.mul jet8 jet23)) (.add (.mul (.x 5) jet206) (.mul jet20 jet39)))) (.scale w1 (.add (.add (.mul (.x 2) raw249) (.mul jet21 jet44)) (.add (.mul (.x 7) raw243) (.mul jet10 jet35))))) (.scale w3 (.add (.add (.mul (.x 3) raw215) (.mul jet12 jet41)) (.add (.mul (.x 6) raw212) (.mul jet22 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet138) (.mul jet13 jet39)) (.add (.mul (.x 8) raw233) (.mul jet8 jet14))))) (.scale w44 raw247)))
def data250 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef1976),(4160,coef2245),(262145,coef363),(266240,coef2246),(16777280,coef2247),
     (1073741888,coef375),(68719476800,coef1688)])]
def raw251 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) raw249) (.mul jet21 jet23)) (.add (.mul (.x 7) jet206) (.mul jet20 jet35)))) (.scale w1 (.add (.add (.mul (.x 1) raw215) (.mul jet12 jet38)) (.add (.mul (.x 6) raw214) (.mul jet9 jet40))))) (.scale w1 (.add (.add (.mul (.x 3) jet138) (.mul jet13 jet41)) (.add (.mul (.x 8) raw212) (.mul jet22 jet14))))) (.scale w1 (.add (.add (.mul (.x 5) raw215) (.mul jet12 jet39)) (.add (.mul (.x 6) raw233) (.mul jet8 jet40))))) (.scale w1 raw231)))
def data251 : Step.Table :=
  [(0,[]),
   (1,[(64,coef738)]),
   (2,[(2,coef56),(128,coef218),(4097,coef2248),(8192,coef2249),(262208,coef2250),
     (524288,coef649),(16777217,coef2251),(16781312,coef1877),(33554432,coef2252),(1073741825,coef2253),
     (1073745920,coef2254),(1090519040,coef2255),(2147483648,coef2256),(68719476737,coef282),(68719480832,coef1838)]),
   (3,[(66,coef2257),(192,coef2258),(4161,coef2259),(8256,coef2260),(262146,coef1228),
     (262272,coef2261),(266241,coef2262),(270336,coef2263),(524352,coef2264),(786432,coef836),
     (16777281,coef2265),(16781376,coef2266),(17039361,coef2267),(17043456,coef2268),(33554496,coef2269),
     (33816576,coef2270),(1073741889,coef2271),(1073745984,coef2272),(1074003969,coef2273),(1074008064,coef2274),
     (1090519104,coef2275),(1090781184,coef2276),(2147483712,coef2277),(2147745792,coef2278),(68719476801,coef2279),
     (68719480896,coef2280),(68719738881,coef2101),(68719742976,coef2281),(68736254016,coef2282),(68736516096,coef2283),
     (69793218624,coef2284),(69793480704,coef2285),(137438953536,coef2286)])]
def raw252 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet206) (.mul jet20 jet23)) (.add (.mul (.x 0) jet206) (.mul jet20 jet23)))) (.scale w17 (.add (.add (.mul (.x 2) raw243) (.mul jet10 jet44)) (.add (.mul (.x 2) raw243) (.mul jet10 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) raw215) (.mul jet12 jet44)) (.add (.mul (.x 6) raw243) (.mul jet10 jet40))))) (.scale w18 (.add (.add (.mul (.x 3) raw249) (.mul jet21 jet41)) (.add (.mul (.x 7) raw212) (.mul jet22 jet35))))) (.scale w19 (.add (.add (.mul (.x 4) raw213) (.mul jet11 jet29)) (.add (.mul (.x 4) raw213) (.mul jet11 jet29))))) (.scale w20 (.add (.add (.mul (.x 4) raw215) (.mul jet12 jet29)) (.add (.mul (.x 6) raw213) (.mul jet11 jet40))))) (.scale w21 (.add (.add (.mul (.x 6) raw215) (.mul jet12 jet40)) (.add (.mul (.x 6) raw215) (.mul jet12 jet40))))) (.zero)))
def data252 : Step.Table :=
  [(0,[]),
   (1,[(1,coef164),(4096,coef2287)]),
   (2,[(4160,coef1728),(266240,coef172),(16777280,coef1728),(17039360,coef2288),(1073741888,coef322),
     (1074003968,coef514),(68719476800,coef2289)])]
def raw253 : Step := (.wrap (.add (.add (.scale w24 (.add (.add (.mul (.x 0) raw213) (.mul jet11 jet23)) (.add (.mul (.x 4) jet206) (.mul jet20 jet29)))) (.scale w0 (.add (.add (.mul (.x 4) jet138) (.mul jet13 jet29)) (.add (.mul (.x 8) raw213) (.mul jet11 jet14))))) (.zero)))
def data253 : Step.Table :=
  [(0,[]),
   (1,[(64,coef176)]),
   (2,[(128,coef2290),(4097,coef670),(8192,coef2291),(262208,w46),(16777217,coef670),
     (16781312,coef2292),(33554432,coef1235),(1073741825,coef369),(1073745920,coef1288),(2147483648,coef369)]),
   (3,[(66,coef2293),(192,coef2294),(4161,coef2295),(8256,coef2296),(262272,coef2297),
     (266241,coef2298),(270336,coef1557),(524352,coef410),(16777281,coef2299),(16781376,coef2300),
     (17039361,coef2298),(17043456,coef2301),(33554496,coef2302),(33816576,coef2303),(1073741889,coef2304),
     (1073745984,coef2305),(1074003969,coef2306),(1074008064,coef2307),(1090519104,coef2308),(1090781184,coef2309),
     (2147483712,coef2310),(2147745792,coef2311),(68719476801,coef1183),(68719480896,coef2312),(68719738881,coef2138),
     (68719742976,coef2313),(68736254016,coef2314),(68736516096,coef2315),(69793218624,coef2316),(69793480704,coef2317),
     (137438953536,coef2318)])]
def raw254 : Step := (.wrap (.add (.zero) (.scale w1 raw242)))
def data254 : Step.Table :=
  [(0,[]),
   (1,[(1,coef380),(4096,coef955)]),
   (2,[(65,coef510),(4160,coef2319),(262145,coef64),(266240,coef159),(16777280,coef2320),
     (17039360,coef67),(1073741888,coef719),(1074003968,coef69),(68719476800,coef1642)])]
def raw255 : Step := (.save (.add (.add (.add (.mul (.x 0) raw243) (.mul jet10 jet23)) (.add (.mul (.x 1) raw235) (.mul jet4 jet38))) (.add (.mul (.x 2) jet94) (.mul jet44 jet44))))
def raw256 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w22 (.add (.add (.mul (.x 0) raw213) (.mul jet11 jet23)) (.add (.mul (.x 4) jet206) (.mul jet20 jet29)))) (.scale w22 (.add (.add (.mul (.x 1) raw249) (.mul jet21 jet38)) (.add (.mul (.x 7) raw214) (.mul jet9 jet35))))) (.scale w0 (.add (.add (.mul (.x 2) jet138) (.mul jet13 jet44)) (.add (.mul (.x 8) raw243) (.mul jet10 jet14))))) (.scale w23 (.add (.add (.mul (.x 5) raw249) (.mul jet21 jet39)) (.add (.mul (.x 7) raw233) (.mul jet8 jet35))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) raw238) (.mul jet6 jet23)) (.add (.mul (.x 3) jet208) (.mul jet2 jet41)))) (.scale w10 (.add (.add (.mul (.x 1) raw239) (.mul jet5 jet38)) (.add (.mul (.x 6) raw234) (.mul jet19 jet40))))) (.scale w0 (.add (.add (.mul (.x 2) raw244) (.mul jet1 jet44)) (.add (.mul (.x 5) raw235) (.mul jet4 jet39))))) (.scale w10 (.add (.add (.mul (.x 3) jet140) (.mul jet7 jet41)) (.add (.mul (.x 8) raw238) (.mul jet6 jet14))))))) (.scale negOne raw255)))
def data256 : Step.Table :=
  [(0,[]),
   (1,[(64,coef2321)]),
   (2,[(2,coef2322),(128,coef2323),(4097,coef2324),(8192,coef2325),(262208,coef2326),
     (524288,coef2327),(16777217,coef2328),(16781312,coef1458),(33554432,coef2329),(1073741825,coef2330),
     (1073745920,coef2331),(1090519040,coef2332),(2147483648,coef2333),(68719476737,coef2334),(68719480832,coef2335)]),
   (3,[(66,coef2336),(192,coef2337),(4161,coef2338),(8256,coef2339),(262146,coef2340),
     (262272,coef2341),(266241,coef2342),(270336,coef2343),(524352,coef2344),(16777281,coef2345),
     (16781376,coef2346),(17039361,coef2347),(17043456,coef2348),(33554496,coef2349),(1073741889,coef2350),
     (1073745984,coef2351),(1074003969,coef2352),(1074008064,coef2353),(1090519104,coef2354),(1090781184,coef2355),
     (2147483712,coef2356),(2147745792,coef2357),(68719476801,coef2358),(68719480896,coef2359),(68719738881,coef2360),
     (68719742976,coef2361),(68736254016,coef2362),(68736516096,coef2363),(69793218624,coef2364),(69793480704,coef1365),
     (137438953536,coef2365)])]
def raw257 : Step := (.wrap (.add (.add (.scale w38 (.add (.mul (.x 3) jet40) (.mul (.x 6) jet41))) (.scale w24 (.add (.mul (.x 4) jet35) (.mul (.x 7) jet29)))) (.scale w50 jet124)))
def data257 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4160,coef1046),(262145,coef2366),(266240,coef2367),(16777280,coef2368),(1073741888,coef1053),
     (68719476800,coef2369)])]

theorem batch04 :
    (((((raw212.verify data212 &&
    raw213.verify data213) &&
    (raw214.verify data214 &&
    raw215.verify data215)) &&
    ((raw217.verify data217 &&
    raw219.verify data219) &&
    (raw222.verify data222 &&
    raw224.verify data224))) &&
    (((raw225.verify data225 &&
    raw226.verify data226) &&
    (raw227.verify data227 &&
    raw229.verify data229)) &&
    ((raw230.verify data230 &&
    raw231.verify data231) &&
    (raw232.verify data232 &&
    (raw233.verify data233 &&
    raw234.verify data234))))) &&
    ((((raw235.verify data235 &&
    raw236.verify data236) &&
    (raw237.verify data237 &&
    raw238.verify data238)) &&
    ((raw239.verify data239 &&
    raw243.verify data243) &&
    (raw244.verify data244 &&
    raw247.verify data247))) &&
    (((raw248.verify data248 &&
    raw249.verify data249) &&
    (raw250.verify data250 &&
    raw251.verify data251)) &&
    ((raw252.verify data252 &&
    raw253.verify data253) &&
    (raw254.verify data254 &&
    (raw256.verify data256 &&
    raw257.verify data257)))))) = true := by
  decide +kernel

def jet212 : Step := raw212.supply data212 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch04)))))
def jet213 : Step := raw213.supply data213 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch04)))))
def jet214 : Step := raw214.supply data214 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch04)))))
def jet215 : Step := raw215.supply data215 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch04)))))
def jet217 : Step := raw217.supply data217 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch04)))))
def jet219 : Step := raw219.supply data219 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch04)))))
def jet222 : Step := raw222.supply data222 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch04)))))
def jet224 : Step := raw224.supply data224 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch04)))))
def jet225 : Step := raw225.supply data225 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch04)))))
def jet226 : Step := raw226.supply data226 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch04)))))
def jet227 : Step := raw227.supply data227 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch04)))))
def jet229 : Step := raw229.supply data229 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch04)))))
def jet230 : Step := raw230.supply data230 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch04)))))
def jet231 : Step := raw231.supply data231 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch04)))))
def jet232 : Step := raw232.supply data232 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch04)))))
def jet233 : Step := raw233.supply data233 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch04))))))
def jet234 : Step := raw234.supply data234 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch04))))))
def jet235 : Step := raw235.supply data235 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch04)))))
def jet236 : Step := raw236.supply data236 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch04)))))
def jet237 : Step := raw237.supply data237 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch04)))))
def jet238 : Step := raw238.supply data238 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch04)))))
def jet239 : Step := raw239.supply data239 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch04)))))
def jet243 : Step := raw243.supply data243 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch04)))))
def jet244 : Step := raw244.supply data244 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch04)))))
def jet247 : Step := raw247.supply data247 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch04)))))
def jet248 : Step := raw248.supply data248 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch04)))))
def jet249 : Step := raw249.supply data249 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch04)))))
def jet250 : Step := raw250.supply data250 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch04)))))
def jet251 : Step := raw251.supply data251 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch04)))))
def jet252 : Step := raw252.supply data252 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch04)))))
def jet253 : Step := raw253.supply data253 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch04)))))
def jet254 : Step := raw254.supply data254 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch04)))))
def jet256 : Step := raw256.supply data256 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch04))))))
def jet257 : Step := raw257.supply data257 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch04))))))

end
end Ericksen.AppendixJ.Contact
